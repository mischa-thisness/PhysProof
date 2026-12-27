"""Cut the ported Osterwalder-Schrader sources to what PhysProof uses.

Usage:
  trim.py ranges WORKSPACE OUT.tsv            list every declaration of the port, its lines, and whether PhysProof needs it
  trim.py cut PORT RANGES.tsv OSR GF OUT OURS write OUT/os-reconstruction and OUT/gaussian-field

PORT is the full port, OSR and GF are checkouts of the two sources at the commits below.
A declaration goes if no PhysProof constant depends on it, it carries no attribute, it is not an
instance or notation, and its name does not occur in any remaining text. A module goes if nothing is left.
"""
import collections, os, re, shutil, subprocess, sys

OSR_URL, OSR_COMMIT = "https://github.com/xiyin137/OSreconstruction", "cf0904e34a7c146a9f312f601e3707dca4a87697"
GF_URL, GF_COMMIT = "https://github.com/mrdouglasny/gaussian-field", "e28a381288f0c6cdd275f9fd84cfb1b20feea957"
DATE = "2026-12-26"
OURS = os.environ.get("OURS", "PhysProof.Physics.QFT.Reconstruction")
ROOTS = ["OSReconstruction", "GaussianField", "GeneralResults", "Nuclear", "SchwartzNuclear", "SmoothCircle", "HeatKernel", "Lattice"]
BRIDGE = "OSReconstruction.PhysProofBridge."

LEAN = """import %s.PseudoscalarExample
open Lean
partial def go (env : Environment) : List Name → NameSet → NameSet
  | [], s => s
  | n :: r, s => if s.contains n then go env r s else
    match env.find? n with
    | none => go env r (s.insert n)
    | some c => go env ((c.getUsedConstantsAsSet.toList) ++ r) (s.insert n)
run_cmd do
  let env ← getEnv
  let mut start : List Name := []
  for (md, dat) in env.header.moduleNames.zip env.header.moduleData do
    if md.toString.startsWith "%s." then start := dat.constNames.toList ++ start
  let s := go env start {}
  let roots : List Name := [%s]
  let mut out := ""
  for (md, dat) in env.header.moduleNames.zip env.header.moduleData do
    if roots.contains md.getRoot then
      out := out ++ s!"{md}\\t\\tfalse\\t0\\t0\\n"
      for n in dat.constNames do
        if let some r := declRangeExt.find? (level := .server) env n then
          out := out ++ s!"{md}\\t{n}\\t{s.contains n}\\t{r.range.pos.line}\\t{r.range.endPos.line}\\n"
  IO.FS.writeFile "%s" out
"""

IMPORT = re.compile(r"^((?:public |meta |private )*import (?:all )?)(\S+)\s*$")
NOTICE = re.compile(r"\A/- (?:Modified|Added|Adapted) for PhysProof.*?-/\n", re.S)
TOKEN = re.compile(r"[A-Za-z_\u0370-\u03ff\u1f00-\u1fff\u2070-\u209c\u2100-\u214f][\w'\u0370-\u03ff\u2070-\u209c\u2100-\u214f!?]*")
IN_LINE = re.compile(r"^\s*(set_option|open|omit|include|variable)\b.*\bin\s*$")
MODS = r"((?:private|protected|noncomputable|public|scoped|local)\s+)*"
DECL = re.compile(r"\b(theorem|lemma|def|abbrev|structure|instance|inductive|notation|class|attribute|macro|syntax|elab)\b")


def bare(t):
    return re.sub(r"--.*", "", re.sub(r"/-.*?-/", "", t, flags=re.S))


def path(m):
    return m.replace(".", "/") + ".lean"


def ranges(ws, out):
    src = os.path.join(ws, "Ranges.lean")
    open(src, "w").write(LEAN % (OURS, OURS, ", ".join("`" + r for r in ROOTS), os.path.abspath(out)))
    try:
        subprocess.run(["lake", "env", "lean", src], cwd=ws, check=True)
    finally:
        os.remove(src)


def cut(port, tsv, osr, gf, out, ours):
    text, dec = {}, collections.defaultdict(dict)
    for l in open(tsv):
        m, n, used, a, b = l.rstrip("\n").split("\t")
        if m not in text:
            text[m] = NOTICE.sub("", open(os.path.join(port, path(m))).read()).split("\n")
            off = open(os.path.join(port, path(m))).read().count("\n") + 1 - len(text[m])
        if int(a):
            e = dec[m].setdefault((int(a) - off, int(b) - off), [False, set()])
            e[0] |= used == "true"
            e[1].add(n)
    blocks = {}
    for m, d in dec.items():
        keep = [r for r, e in d.items() if e[0]]
        for (a, b), e in d.items():
            if e[0] or any(x <= b and a <= y for x, y in keep):
                continue
            src = bare("\n".join(text[m][a - 1:b])).lstrip()
            if not re.match(MODS + r"(theorem|lemma|def|abbrev|structure|inductive)\b", src):
                continue
            s = a
            while s > 1 and IN_LINE.match(text[m][s - 2]):
                s -= 1
            blocks[m, a, b] = s, b, {n.split(".")[-1] for n in e[1]}
    base = set()
    for d, _, fs in os.walk(ours):
        for f in fs:
            base |= set(TOKEN.findall(bare(open(os.path.join(d, f)).read())))
    while True:
        gone = collections.defaultdict(set)
        for (m, _, _), (s, e, _) in blocks.items():
            gone[m] |= set(range(s, e + 1))
        rest = {m: "\n".join(x for i, x in enumerate(L, 1) if i not in gone[m]) for m, L in text.items()}
        seen = set(base)
        for t in rest.values():
            seen |= set(TOKEN.findall(bare(t)))
        back = [k for k, v in blocks.items() if v[2] & seen]
        if not back:
            break
        for k in back:
            del blocks[k]
    drop = {m for m, t in rest.items() if not DECL.search(bare(t))}

    def imports(m, done):
        if m not in drop:
            return [m]
        if m in done:
            return []
        done.add(m)
        return [j for l in text[m] for q in [IMPORT.match(l)] if q for j in imports(q.group(2), done)]

    stat, rows, lines = collections.Counter(), [], 0
    trees = {"os-reconstruction": osr, "gaussian-field": gf}
    for t in trees:
        shutil.rmtree(os.path.join(out, t), ignore_errors=True)
    for m in text:
        if m in drop:
            continue
        L, have = [], set()
        for l in rest[m].split("\n"):
            q = IMPORT.match(l)
            for j in imports(q.group(2), set()) if q else [None]:
                if j is None:
                    L.append(l)
                elif (q.group(1), j) not in have:
                    have.add((q.group(1), j))
                    L.append(q.group(1) + j)
        s = re.sub(r"\n{3,}", "\n\n", "\n".join(L)).rstrip() + "\n"
        tree = "os-reconstruction" if m.split(".")[0] == "OSReconstruction" else "gaussian-field"
        url, com = (OSR_URL, OSR_COMMIT) if tree == "os-reconstruction" else (GF_URL, GF_COMMIT)
        up = os.path.join(trees[tree], path(m))
        if m.startswith(BRIDGE):
            kind = "adapted"
            head = f"/- Adapted for PhysProof, {DATE}, from {url} commit {com[:12]}:\ncopies of declarations of that project with changed hypotheses. SPDX-License-Identifier: Apache-2.0 -/\n"
        elif not os.path.exists(up):
            kind, head = "added", f"/- Added for PhysProof, {DATE}; builds on {url}.\nSPDX-License-Identifier: Apache-2.0 -/\n"
        elif open(up).read().rstrip() == s.rstrip():
            kind = "format only"
            head = f"/- Modified for PhysProof, {DATE}, from {url} commit {com[:12]}:\nonly the file format changed; see CHANGES.md. -/\n"
        else:
            kind, head = "modified", f"/- Modified for PhysProof, {DATE}, from {url} commit {com[:12]}:\nported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/\n"
        p = os.path.join(out, tree, path(m))
        os.makedirs(os.path.dirname(p), exist_ok=True)
        s = head + plain(s)
        open(p, "w").write(s)
        lines += s.count("\n")
        stat[tree, kind] += 1
        rows.append((tree, kind, path(m), up, s))
    for tree, d in trees.items():
        shutil.copy(os.path.join(d, "LICENSE"), os.path.join(out, tree, "LICENSE"))
        changes(tree, [r for r in rows if r[0] == tree], os.path.join(out, tree, "CHANGES.md"))
    print("removed declarations", len(blocks), "dropped modules", len(drop), "files", len(rows), "lines", lines, dict(stat))


HEAD = re.compile(r"^((?:@\[[^\]]*\]\s*)*" + MODS.replace("((?:", "(?:(?:") + r"(?:theorem|lemma|def|abbrev|structure|instance|inductive|class)\b[^\n]*(?:\n(?![ \t]*$)(?!(?:theorem|lemma|def|private|noncomputable|end|/-)\b)[^\n]*)*?)(?=:=|\n\s*\n|\bwhere\b|\Z)", re.M)


def plain(s):
    """Write a sealed `module` file as a plain Lean file: only its `module`, `public import` and `public section` lines change."""
    s, a = re.subn(r"^module\n\n?", "", s, count=1, flags=re.M)
    s, b = re.subn(r"^@\[expose\] public section\n\n?", "", s, count=1, flags=re.M)
    assert a == b == 1
    return re.sub(r"^public import ", "import ", s, flags=re.M)


def heads(s):
    d = {}
    for x in HEAD.findall(bare(s)):
        n = re.search(r"\b(?:theorem|lemma|def|abbrev|structure|instance|inductive|class)\s+([^\s\[\(\{:]+)", x)
        if n:
            d[n.group(1)] = re.sub(r"\s+", " ", x).strip()
    return d


def changes(tree, rows, p):
    url, com = (OSR_URL, OSR_COMMIT) if tree == "os-reconstruction" else (GF_URL, GF_COMMIT)
    c = collections.Counter(r[1] for r in rows)
    w = [f"# Changes from the source\n\nSource: {url}, commit `{com}`, Apache-2.0.\n",
         "Files: " + ", ".join(f"{v} {k}" for k, v in sorted(c.items())) + ". Declarations and modules that PhysProof does not use were removed by `trim.py`.\n",
         "Every file is stored in Lean's plain format instead of the sealed `module` format: the lines `module` and `@[expose] public section` are gone, and `public import` became `import`. Lean maps a sealed file five times and a plain file once, and Linux allows 65,530 mappings per process. In the files counted as format only, nothing else changed.\n",
         "The lists compare declaration headings (name, arguments, statement) as text. Removed declarations are not listed.\n"]
    for k in ("added", "adapted"):
        if c[k]:
            w.append(f"## {k.capitalize()} files\n\n" + "".join(f"- `{r[2]}`\n" for r in rows if r[1] == k))
    w.append("## Files with changed or added headings\n")
    for _, k, f, up, s in rows:
        if k != "modified":
            continue
        a, b = heads(open(up).read()), heads(s)
        dif, new = [n for n in b if n in a and a[n] != b[n]], [n for n in b if n not in a]
        if dif or new:
            w.append(f"### `{f}`\n" + "".join(f"- {t}: " + ", ".join(f"`{y}`" for y in x) + "\n" for t, x in (("Changed", dif), ("Added", new)) if x))
    open(p, "w").write("\n".join(w))


if __name__ == "__main__":
    a = sys.argv
    if a[1] == "ranges":
        ranges(a[2], a[3])
    else:
        cut(a[2], a[3], a[4], a[5], a[6], a[7])
