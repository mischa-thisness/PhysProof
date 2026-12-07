import PhysProof.Foundations.AlgorithmicInfo.BusyBeaver
import PhysProof.Util.AssertPureKernel
import PhysProofISA.Rv64Isa
import PhysProofISA.Sv39Mmu
import PhysProofISA.Stage3Isa
import PhysProofSoC.SocCore
import PhysProofSoC.RefinementProof
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Util.AssertNoSorry

/-! Busy Beaver Hardware Bridge — Couples BusyBeaver finite-state horizons and BBFuelSize dominance to Stage3Isa and SocCore RTL. -/

set_option linter.style.longLine false

namespace PhysProof.BusyBeaverHardwareBridge

open PhysProof.BusyBeaver
open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofSoC.SocCore
open PhysProofSoC.RefinementProof

def bitVecEquivFin (B : ℕ) : BitVec B ≃ Fin (2 ^ B) where
  toFun x := x.toFin
  invFun i := BitVec.ofFin i
  left_inv x := BitVec.ofFin_toFin x
  right_inv i := BitVec.toFin_ofFin i

local instance instFintypeBitVec (B : ℕ) : Fintype (BitVec B) :=
  Fintype.ofEquiv (Fin (2 ^ B)) (bitVecEquivFin B).symm

private lemma card_bitVec (B : ℕ) : Fintype.card (BitVec B) = 2 ^ B := by
  rw [Fintype.card_congr (bitVecEquivFin B), Fintype.card_fin]

noncomputable def bitVecEquivBits (B : ℕ) : BitVec B ≃ (Fin B → Bool) :=
  Fintype.equivOfCardEq (by rw [card_bitVec, Fintype.card_pi, Fintype.card_bool]; simp)

private lemma iterate_conj {α β : Type} (e : α ≃ β) (f : α → α) (x : α) (t : ℕ) :
    (fun y => e (f (e.symm y)))^[t] (e x) = e (f^[t] x) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, e.symm_apply_apply]

theorem bitvec_orbit_revisits (B : ℕ) (step : BitVec B → BitVec B) (s₀ : BitVec B) :
    ∃ i j : ℕ, i < j ∧ j ≤ 2 ^ B ∧ step^[i] s₀ = step^[j] s₀ := by
  obtain ⟨i, j, hij, hj, heq⟩ := finite_state_orbit_revisits step s₀
  rw [card_bitVec] at hj
  exact ⟨i, j, hij, hj, heq⟩

theorem bitvec_reachability_lt_two_pow (B : ℕ) (step : BitVec B → BitVec B) (s₀ : BitVec B)
    (P : BitVec B → Prop) (h : ∃ t : ℕ, P (step^[t] s₀)) :
    ∃ t : ℕ, t < 2 ^ B ∧ P (step^[t] s₀) := by
  let e := bitVecEquivBits B
  let step' : (Fin B → Bool) → (Fin B → Bool) := fun y => e (step (e.symm y))
  let P' : (Fin B → Bool) → Prop := fun y => P (e.symm y)
  have h' : ∃ t : ℕ, P' (step'^[t] (e s₀)) := by
    obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    dsimp only [P', step']
    rw [iterate_conj e step s₀ t, e.symm_apply_apply]
    exact ht
  obtain ⟨t, ht, hPt⟩ := bitvec_machine_reachability_lt_two_pow B step' (e s₀) P' h'
  refine ⟨t, ht, ?_⟩
  dsimp only [P', step'] at hPt
  rw [iterate_conj e step s₀ t, e.symm_apply_apply] at hPt
  exact hPt

theorem runStage3Umode_eq_iterate (n : ℕ) (st : Stage3State) :
    runStage3Umode n st = stepStage3WhileUmode^[n] st := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
    rw [runStage3Umode, Function.iterate_succ_apply, ih]

theorem runStage3Umode_add (a b : ℕ) (st : Stage3State) :
    runStage3Umode (a + b) st = runStage3Umode b (runStage3Umode a st) := by
  rw [runStage3Umode_eq_iterate, runStage3Umode_eq_iterate, runStage3Umode_eq_iterate,
    Nat.add_comm a b, Function.iterate_add_apply]

theorem rtlRunUmode_add (a b : ℕ) (s : SocState) :
    rtlRunUmode (a + b) s = rtlRunUmode b (rtlRunUmode a s) := by
  induction a generalizing s with
  | zero => simp [rtlRunUmode]
  | succ j ih =>
    have hsplit : j + 1 + b = (j + b) + 1 := by omega
    rw [hsplit, rtlRunUmode, rtlRunUmode, ih]

private theorem bumpWalk_privMode' (st : Stage3State) :
    (bumpWalk st).privMode = st.privMode := by
  unfold bumpWalk; split <;> rfl

private theorem rtlRun_halted_noop' (k : ℕ) (s : SocState)
    (hH : (s.arch.halted || s.arch.trapped) = true) :
    (rtlRun k s).arch = s.arch ∧ (rtlRun k s).phase = s.phase := by
  induction k generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have hstep : (rtlStep s).arch = s.arch ∧ (rtlStep s).phase = s.phase := by
      unfold rtlStep; simp [hH]
    have hH' : ((rtlStep s).arch.halted || (rtlStep s).arch.trapped) = true := by
      rw [hstep.1]; exact hH
    have hr := ih (rtlStep s) hH'
    exact ⟨hr.1.trans hstep.1, hr.2.trans hstep.2⟩

private theorem rtlStep_non_wb_arch' (st : SocState) (h : st.phase ≠ .wb) :
    (rtlStep st).arch = st.arch := by
  unfold rtlStep
  split
  · rfl
  · cases hp : st.phase with
    | fetch =>
      dsimp only
      cases translateStage3 st.arch st.arch.pc 4 .exec with
      | pageFault => rfl
      | accessFault => rfl
      | ok pcPa => dsimp only; split <;> rfl
    | decode => rfl
    | exec => rfl
    | wb => exact False.elim (h hp)

private theorem rtlStep_phase_fetch' (st : SocState)
    (hH : (st.arch.halted || st.arch.trapped) = false) (hp : st.phase = .fetch) :
    (rtlStep st).phase = .decode := by
  unfold rtlStep
  simp only [hH, Bool.false_eq_true, ↓reduceIte, hp]
  cases translateStage3 st.arch st.arch.pc 4 .exec with
  | pageFault => rfl
  | accessFault => rfl
  | ok pcPa => dsimp only; split <;> rfl

private theorem rtlStep_phase_decode' (st : SocState)
    (hH : (st.arch.halted || st.arch.trapped) = false) (hp : st.phase = .decode) :
    (rtlStep st).phase = .exec := by
  unfold rtlStep
  simp only [hH, Bool.false_eq_true, ↓reduceIte, hp]

private theorem rtlStep_phase_exec' (st : SocState)
    (hH : (st.arch.halted || st.arch.trapped) = false) (hp : st.phase = .exec) :
    (rtlStep st).phase = .wb ∧ (rtlStep st).pendingArch = (execDatapath st).nextArch := by
  unfold rtlStep
  simp only [hH, Bool.false_eq_true, ↓reduceIte, hp, and_self]

private theorem rtlStep_phase_wb' (st : SocState)
    (hH : (st.arch.halted || st.arch.trapped) = false) (hp : st.phase = .wb) :
    (rtlStep st).arch = st.pendingArch ∧ (rtlStep st).phase = .fetch := by
  unfold rtlStep
  simp only [hH, Bool.false_eq_true, ↓reduceIte, hp, and_self]

private theorem umode_csr_noop_stage3Pmp' (st : Stage3State) (csr : BitVec 12) (v : BitVec 64)
    (hNotLt : ¬ (PRIV_U < csrMinPriv csr)) (hPmp : stage3PmpActive st) :
    stage3PmpActive (writeCsr3 st csr v) := by
  have hZero : csrMinPriv csr = PRIV_U := by
    have hle : (csrMinPriv csr).toNat ≤ 0 := by
      have h0 : ¬ ((0#2 : BitVec 2) < csrMinPriv csr) := hNotLt
      rw [BitVec.lt_def] at h0
      simp at h0
      omega
    exact BitVec.eq_of_toNat_eq (by simp [PRIV_U]; omega)
  have hne : ∀ c : BitVec 12, csrMinPriv c = PRIV_M → (csr == c) = false := by
    intro c hcM
    apply beq_false_of_ne
    intro heq
    subst heq
    rw [hZero] at hcM
    cases hcM
  unfold writeCsr3
  simp only [hne CSR_PMPCFG0 (by decide), hne CSR_PMPADDR0 (by decide), hne CSR_PMPADDR1 (by decide),
    hne CSR_PMPADDR2 (by decide), hne CSR_PMPADDR3 (by decide), hne CSR_PMPADDR4 (by decide),
    hne CSR_PMPADDR5 (by decide), hne CSR_PMPADDR6 (by decide), hne CSR_PMPADDR7 (by decide),
    Bool.false_eq_true, ↓reduceIte]
  by_cases c0 : csr == CSR_MSTATUS; · simp [c0]; exact hPmp
  simp only [c0, Bool.false_eq_true, ↓reduceIte]
  by_cases c1 : csr == CSR_MTVEC; · simp [c1]; exact hPmp
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : csr == CSR_MEPC; · simp [c2]; exact hPmp
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  by_cases c3 : csr == CSR_MCAUSE; · simp [c3]; exact hPmp
  simp only [c3, Bool.false_eq_true, ↓reduceIte]
  by_cases c4 : csr == CSR_MTVAL; · simp [c4]; exact hPmp
  simp only [c4, Bool.false_eq_true, ↓reduceIte]
  by_cases c5 : csr == CSR_SATP
  · simp only [c5, ↓reduceIte]; exact hPmp
  · simp only [c5, Bool.false_eq_true, ↓reduceIte]; exact hPmp

private theorem umode_writeSocCsr_preserves_stage3Pmp' (s : SocState) (st : Stage3State)
    (csr : BitVec 12) (v : BitVec 64) (hNotLt : ¬ (PRIV_U < csrMinPriv csr))
    (hPmp : stage3PmpActive st) :
    stage3PmpActive (writeSocCsr s st csr v).1 := by
  unfold writeSocCsr
  by_cases c0 : csr == CSR_SSTATUS; · simp [c0]; exact hPmp
  simp only [c0, Bool.false_eq_true, ↓reduceIte]
  by_cases c1 : csr == CSR_STVEC; · simp [c1]; exact hPmp
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : csr == CSR_SSCRATCH; · simp [c2]; exact hPmp
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  by_cases c3 : csr == CSR_SEPC; · simp [c3]; exact hPmp
  simp only [c3, Bool.false_eq_true, ↓reduceIte]
  by_cases c4 : csr == CSR_SCAUSE; · simp [c4]; exact hPmp
  simp only [c4, Bool.false_eq_true, ↓reduceIte]
  by_cases c5 : csr == CSR_STVAL; · simp [c5]; exact hPmp
  simp only [c5, Bool.false_eq_true, ↓reduceIte]
  exact umode_csr_noop_stage3Pmp' st csr v hNotLt hPmp

private theorem execDatapath_umode_preserves_stage3Pmp' (s : SocState)
    (hPmp : stage3PmpActive s.arch) (hU : s.arch.privMode = PRIV_U) :
    stage3PmpActive (execDatapath s).nextArch := by
  let stf := bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }
  have hPmpF : stage3PmpActive stf := by unfold stf bumpWalk; split <;> exact hPmp
  have hUF : stf.privMode = PRIV_U := by rw [bumpWalk_privMode']; exact hU
  have hTrap : ∀ (st : Stage3State) (c tv : BitVec 64),
      stage3PmpActive st → stage3PmpActive (trap3 st c tv) := by
    intro st c tv hp; unfold trap3; split <;> exact hp
  have hReg : ∀ (st : Stage3State) (rd : BitVec 5) (v : BitVec 64),
      stage3PmpActive st → stage3PmpActive (writeReg3 st rd v) := by
    intro st rd v hp; unfold writeReg3; split <;> exact hp
  have hLoad : ∀ nextPc rd va w sgn, stage3PmpActive (hwDoLoad s stf nextPc rd va w sgn).nextArch := by
    intro nextPc rd va w sgn
    have hPmpW : stage3PmpActive (bumpWalk stf) := by unfold bumpWalk; split <;> exact hPmpF
    unfold hwDoLoad; dsimp only
    cases translateStage3 (bumpWalk stf) va w .read with
    | pageFault => exact hTrap _ _ _ hPmpW
    | accessFault => exact hTrap _ _ _ hPmpW
    | ok pa =>
      cases w with
      | zero => exact hTrap _ _ _ hPmpW
      | succ w1 =>
        cases w1 with
        | zero =>
          dsimp only
          by_cases hU0 : (UART0_BASE <= pa && pa < UART0_BASE + 8#64) = true
          · simp only [hU0, ↓reduceIte, mkOutcome]; exact hReg _ _ _ hPmpW
          · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
            by_cases hDr : inDram pa = true
            · simp only [hDr, ↓reduceIte, mkOutcome]; exact hReg _ _ _ hPmpW
            · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
        | succ w2 =>
          cases w2 with
          | zero =>
            dsimp only
            by_cases hDr : inDramRange pa 2 = true
            · simp only [hDr, ↓reduceIte, mkOutcome]; exact hReg _ _ _ hPmpW
            · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
          | succ w3 =>
            cases w3 with
            | zero => exact hTrap _ _ _ hPmpW
            | succ w4 =>
              cases w4 with
              | zero =>
                dsimp only
                by_cases hDr : inDramRange pa 4 = true
                · simp only [hDr, ↓reduceIte, mkOutcome]; exact hReg _ _ _ hPmpW
                · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
              | succ w5 =>
                cases w5 with
                | zero => exact hTrap _ _ _ hPmpW
                | succ w6 =>
                  cases w6 with
                  | zero => exact hTrap _ _ _ hPmpW
                  | succ w7 =>
                    cases w7 with
                    | zero => exact hTrap _ _ _ hPmpW
                    | succ w8 =>
                      cases w8 with
                      | zero =>
                        dsimp only
                        cases (hwLoad64Phys s (bumpWalk stf) pa).1
                        · exact hTrap _ _ _ hPmpW
                        · exact hReg _ _ _ hPmpW
                      | succ _ => exact hTrap _ _ _ hPmpW
  have hStore : ∀ nextPc va val w, stage3PmpActive (hwDoStore s stf nextPc va val w).nextArch := by
    intro nextPc va val w
    have hPmpW : stage3PmpActive (bumpWalk stf) := by unfold bumpWalk; split <;> exact hPmpF
    unfold hwDoStore; dsimp only
    cases translateStage3 (bumpWalk stf) va w .write with
    | pageFault => exact hTrap _ _ _ hPmpW
    | accessFault => exact hTrap _ _ _ hPmpW
    | ok pa =>
      cases w with
      | zero => exact hTrap _ _ _ hPmpW
      | succ w1 =>
        cases w1 with
        | zero =>
          dsimp only
          by_cases hU0 : (pa == UART0_BASE) = true
          · simp only [hU0, ↓reduceIte, mkOutcome]; exact hPmpW
          · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
            by_cases hUr : (UART0_BASE < pa && pa < UART0_BASE + 8#64) = true
            · simp only [hUr, ↓reduceIte, mkOutcome]; exact hPmpW
            · simp only [hUr, Bool.false_eq_true, ↓reduceIte]
              by_cases hDr : inDram pa = true
              · simp only [hDr, ↓reduceIte, mkOutcome]; exact hPmpW
              · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
        | succ w2 =>
          cases w2 with
          | zero =>
            dsimp only
            by_cases hDr : inDramRange pa 2 = true
            · simp only [hDr, ↓reduceIte, mkOutcome]; exact hPmpW
            · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
          | succ w3 =>
            cases w3 with
            | zero => exact hTrap _ _ _ hPmpW
            | succ w4 =>
              cases w4 with
              | zero =>
                dsimp only
                by_cases hDr : inDramRange pa 4 = true
                · simp only [hDr, ↓reduceIte, mkOutcome]; exact hPmpW
                · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
              | succ w5 =>
                cases w5 with
                | zero => exact hTrap _ _ _ hPmpW
                | succ w6 =>
                  cases w6 with
                  | zero => exact hTrap _ _ _ hPmpW
                  | succ w7 =>
                    cases w7 with
                    | zero => exact hTrap _ _ _ hPmpW
                    | succ w8 =>
                      cases w8 with
                      | zero =>
                        dsimp only
                        by_cases hZ : ((bumpWalk stf).privMode == PRIV_M && (pa == VAULT_ZEROIZE_ADDR)) = true
                        · simp only [hZ, ↓reduceIte, mkOutcome]; exact hPmpW
                        · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
                          by_cases hM : ((bumpWalk stf).privMode == PRIV_M && inSocMmio pa) = true
                          · simp only [hM, ↓reduceIte, mkOutcome]; exact hPmpW
                          · simp only [hM, Bool.false_eq_true, ↓reduceIte]
                            by_cases hDr : inDramRange pa 8 = true
                            · simp only [hDr, ↓reduceIte, mkOutcome]; exact hPmpW
                            · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
                      | succ _ => exact hTrap _ _ _ hPmpW
  unfold execDatapath; dsimp only
  cases s.fetchStatus with
  | pageFault => exact hTrap _ _ _ hPmpF
  | accessFault => exact hTrap _ _ _ hPmpF
  | ok =>
    cases s.decOp with
    | stage3 i3 =>
      unfold execStage3Insn
      cases i3 with
      | fence => exact hPmpF
      | sfenceVma _ _ => dsimp only; split; exact hTrap _ _ _ hPmpF; exact hPmpF
      | base b =>
        unfold execBaseInsn
        cases b with
        | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ => exact hPmpF
        | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ => exact hLoad _ _ _ _ _
        | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ => exact hStore _ _ _ _
        | csrrw rd _ csr | csrrwi rd _ csr =>
          dsimp only
          by_cases hTr : (stf.privMode < csrMinPriv csr || csrReadOnly csr) = true <;> dsimp only [stf] at hTr
          · simp only [hTr, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpF
          · simp only [hTr, Bool.false_eq_true, ↓reduceIte, mkOutcome]
            have hNotLt : ¬ (PRIV_U < csrMinPriv csr) := by
              intro hLt; rw [← hUF] at hLt; dsimp only [stf] at hLt; simp [hLt] at hTr
            exact umode_writeSocCsr_preserves_stage3Pmp' s _ csr _ hNotLt (hReg _ rd _ hPmpF)
        | csrrs rd rs1 csr | csrrc rd rs1 csr | csrrsi rd rs1 csr | csrrci rd rs1 csr =>
          dsimp only
          by_cases hTr : (stf.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true <;>
            dsimp only [stf] at hTr
          · simp only [hTr, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpF
          · simp only [hTr, Bool.false_eq_true, ↓reduceIte, mkOutcome]
            have hNotLt : ¬ (PRIV_U < csrMinPriv csr) := by
              intro hLt; rw [← hUF] at hLt; dsimp only [stf] at hLt; simp [hLt] at hTr
            split
            · exact umode_writeSocCsr_preserves_stage3Pmp' s _ csr _ hNotLt (hReg _ rd _ hPmpF)
            · exact hReg _ rd _ hPmpF
        | ecall | illegal _ => exact hTrap _ _ _ hPmpF
        | wfi | mret => dsimp only; split; exact hTrap _ _ _ hPmpF; exact hPmpF
        | _ => exact hReg _ _ _ hPmpF
      | _ => exact hReg _ _ _ hPmpF
    | sret => dsimp only; split; exact hTrap _ _ _ hPmpF; exact hPmpF
    | ppZeroize _ _ => dsimp only; split; exact hTrap _ _ _ hPmpF; exact hReg _ _ _ hPmpF
    | _ => exact hReg _ _ _ hPmpF

private theorem rtlRunUmode_4_eq_rtlRun_of_umode (st : SocState)
    (hp : st.phase = .fetch) (hU : st.arch.privMode = PRIV_U) :
    rtlRunUmode 4 st = rtlRun 4 st := by
  have hStepU : ∀ x : SocState, x.arch.privMode = PRIV_U → rtlStepWhileUmode x = rtlStep x := by
    intro x hx; unfold rtlStepWhileUmode; simp [hx]
  change rtlStepWhileUmode (rtlStepWhileUmode (rtlStepWhileUmode (rtlStepWhileUmode st))) =
    rtlStep (rtlStep (rtlStep (rtlStep st)))
  rw [hStepU st hU]
  have hA1 : (rtlStep st).arch = st.arch := rtlStep_non_wb_arch' st (by rw [hp]; intro h; cases h)
  rw [hStepU (rtlStep st) (by rw [hA1]; exact hU)]
  have hA2 : (rtlStep (rtlStep st)).arch = st.arch := by
    by_cases hH : (st.arch.halted || st.arch.trapped) = true
    · exact (rtlRun_halted_noop' 2 st hH).1
    · have hP1 := rtlStep_phase_fetch' st (Bool.eq_false_iff.mpr hH) hp
      exact (rtlStep_non_wb_arch' (rtlStep st) (by rw [hP1]; intro h; cases h)).trans hA1
  rw [hStepU (rtlStep (rtlStep st)) (by rw [hA2]; exact hU)]
  have hA3 : (rtlStep (rtlStep (rtlStep st))).arch = st.arch := by
    by_cases hH : (st.arch.halted || st.arch.trapped) = true
    · exact (rtlRun_halted_noop' 3 st hH).1
    · have hHf := Bool.eq_false_iff.mpr hH
      have hP1 := rtlStep_phase_fetch' st hHf hp
      have hH1 : ((rtlStep st).arch.halted || (rtlStep st).arch.trapped) = false := by
        rw [hA1]; exact hHf
      have hP2 := rtlStep_phase_decode' (rtlStep st) hH1 hP1
      exact (rtlStep_non_wb_arch' (rtlStep (rtlStep st)) (by rw [hP2]; intro h; cases h)).trans hA2
  rw [hStepU (rtlStep (rtlStep (rtlStep st))) (by rw [hA3]; exact hU)]

private theorem rtlRunUmode_4_preserves_stage3Pmp (st : SocState)
    (hp : st.phase = .fetch) (hPmp : stage3PmpActive st.arch) :
    stage3PmpActive (rtlRunUmode 4 st).arch := by
  by_cases hU : st.arch.privMode = PRIV_U
  · rw [rtlRunUmode_4_eq_rtlRun_of_umode st hp hU]
    by_cases hH : (st.arch.halted || st.arch.trapped) = true
    · rw [(rtlRun_halted_noop' 4 st hH).1]; exact hPmp
    · have hHf := Bool.eq_false_iff.mpr hH
      have hA1 : (rtlStep st).arch = st.arch :=
        rtlStep_non_wb_arch' st (by rw [hp]; intro h; cases h)
      have hP1 : (rtlStep st).phase = .decode := rtlStep_phase_fetch' st hHf hp
      have hH1 : ((rtlStep st).arch.halted || (rtlStep st).arch.trapped) = false := by
        rw [hA1]; exact hHf
      have hA2 : (rtlStep (rtlStep st)).arch = st.arch :=
        (rtlStep_non_wb_arch' (rtlStep st) (by rw [hP1]; intro h; cases h)).trans hA1
      have hP2 : (rtlStep (rtlStep st)).phase = .exec := rtlStep_phase_decode' (rtlStep st) hH1 hP1
      have hH2 : ((rtlStep (rtlStep st)).arch.halted || (rtlStep (rtlStep st)).arch.trapped) = false := by
        rw [hA2]; exact hHf
      have hA3 : (rtlStep (rtlStep (rtlStep st))).arch = st.arch :=
        (rtlStep_non_wb_arch' (rtlStep (rtlStep st)) (by rw [hP2]; intro h; cases h)).trans hA2
      have hE3 := rtlStep_phase_exec' (rtlStep (rtlStep st)) hH2 hP2
      have hH3 : ((rtlStep (rtlStep (rtlStep st))).arch.halted ||
          (rtlStep (rtlStep (rtlStep st))).arch.trapped) = false := by
        rw [hA3]; exact hHf
      have hW4 := rtlStep_phase_wb' (rtlStep (rtlStep (rtlStep st))) hH3 hE3.1
      change stage3PmpActive (rtlStep (rtlStep (rtlStep (rtlStep st)))).arch
      rw [hW4.1, hE3.2]
      exact execDatapath_umode_preserves_stage3Pmp' (rtlStep (rtlStep st))
        (by rw [hA2]; exact hPmp) (by rw [hA2]; exact hU)
  · have hNeqU : (st.arch.privMode == PRIV_U) = false := beq_false_of_ne hU
    simpa [rtlRunUmode, rtlStepWhileUmode, hNeqU] using hPmp

def OrbitStdStage3 (st₀ : Stage3State) : Prop :=
  ∀ (k : ℕ) (pcPa : BitVec 64),
    let st := runStage3Umode k st₀
    st.privMode = PRIV_U →
    translateStage3 st st.pc 4 .exec = .ok pcPa →
    inDramRange pcPa 4 = true →
    decodeSoc (readU32 st.mem pcPa) = .stage3 (decodeStage3 (readU32 st.mem pcPa))

theorem orbitStdStage3_shift {st₀ : Stage3State} (h : OrbitStdStage3 st₀) :
    OrbitStdStage3 (stepStage3WhileUmode st₀) :=
  fun k pcPa => h (k + 1) pcPa

theorem rtl_umode_orbit_refines_runStage3 (n : ℕ) (s : SocState)
    (hPhase : s.phase = .fetch) (hPmp : stage3PmpActive s.arch)
    (hStd : OrbitStdStage3 s.arch) :
    (rtlRunUmode (4 * n) s).arch = runStage3Umode n s.arch ∧
    (rtlRunUmode (4 * n) s).phase = .fetch := by
  have h4Step : ∀ st : SocState, st.phase = .fetch → stage3PmpActive st.arch →
      OrbitStdStage3 st.arch →
      (rtlRunUmode 4 st).arch = stepStage3WhileUmode st.arch ∧ (rtlRunUmode 4 st).phase = .fetch := by
    intro st hp hP hO
    unfold stepStage3WhileUmode
    by_cases hU : st.arch.privMode = PRIV_U
    · have hEqU : (st.arch.privMode == PRIV_U) = true := beq_iff_eq.mpr hU
      rw [rtlRunUmode_4_eq_rtlRun_of_umode st hp hU, hEqU]
      simp only [↓reduceIte]
      exact rtl_umode_inst_refines_stepStage3 st hp hP hU (fun pcPa hTr hDr => hO 0 pcPa hU hTr hDr)
    · have hNeqU : (st.arch.privMode == PRIV_U) = false := beq_false_of_ne hU
      simp [rtlRunUmode, rtlStepWhileUmode, hNeqU, hp]
  induction n generalizing s with
  | zero => simp [rtlRunUmode, runStage3Umode, hPhase]
  | succ k ih =>
    have hSplit : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [hSplit, rtlRunUmode_add 4 (4 * k) s]
    have hStep := h4Step s hPhase hPmp hStd
    have hPmpNext := rtlRunUmode_4_preserves_stage3Pmp s hPhase hPmp
    have hStdNext : OrbitStdStage3 (rtlRunUmode 4 s).arch := by
      rw [hStep.1]
      exact orbitStdStage3_shift hStd
    have hRest := ih (rtlRunUmode 4 s) hStep.2 hPmpNext hStdNext
    rw [hStep.1] at hRest
    exact hRest

def Stage3UmodeFactorsThrough (B : ℕ) (obs : Stage3State → BitVec B)
    (stepBits : BitVec B → BitVec B) (st₀ : Stage3State) : Prop :=
  ∀ t : ℕ, obs (runStage3Umode (t + 1) st₀) = stepBits (obs (runStage3Umode t st₀))

theorem obs_runStage3Umode_eq_iterate {B : ℕ} {obs : Stage3State → BitVec B}
    {stepBits : BitVec B → BitVec B} {st₀ : Stage3State}
    (hFact : Stage3UmodeFactorsThrough B obs stepBits st₀) (t : ℕ) :
    obs (runStage3Umode t st₀) = stepBits^[t] (obs st₀) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [hFact k, ih, Function.iterate_succ_apply']

theorem stage3_umode_bitvec_reachability_horizon
    (B : ℕ) (obs : Stage3State → BitVec B) (stepBits : BitVec B → BitVec B) (st₀ : Stage3State)
    (hFact : Stage3UmodeFactorsThrough B obs stepBits st₀)
    (P : BitVec B → Prop) (hReach : ∃ t : ℕ, P (obs (runStage3Umode t st₀))) :
    ∃ t : ℕ, t < 2 ^ B ∧ P (obs (runStage3Umode t st₀)) := by
  have hIter : ∃ t : ℕ, P (stepBits^[t] (obs st₀)) := by
    obtain ⟨t, ht⟩ := hReach
    exact ⟨t, obs_runStage3Umode_eq_iterate hFact t ▸ ht⟩
  obtain ⟨t, ht, hPt⟩ := bitvec_reachability_lt_two_pow B stepBits (obs st₀) P hIter
  exact ⟨t, ht, (obs_runStage3Umode_eq_iterate hFact t).symm ▸ hPt⟩

theorem soc_umode_bitvec_horizon_and_watchdog_bound
    (B : ℕ) (s : SocState) (obs : Stage3State → BitVec B) (stepBits : BitVec B → BitVec B)
    (hPhase : s.phase = .fetch) (hPmp : stage3PmpActive s.arch)
    (hStd : OrbitStdStage3 s.arch)
    (hFact : Stage3UmodeFactorsThrough B obs stepBits s.arch) :
    (∃ i j : ℕ, i < j ∧ j ≤ 2 ^ B ∧
      obs (rtlRunUmode (4 * i) s).arch = obs (rtlRunUmode (4 * j) s).arch) ∧
    (∀ P : BitVec B → Prop,
      (∃ t : ℕ, P (obs (rtlRunUmode (4 * t) s).arch)) →
      ∃ t : ℕ, t < 2 ^ B ∧ P (obs (rtlRunUmode (4 * t) s).arch)) := by
  have hRef : ∀ t : ℕ, obs (rtlRunUmode (4 * t) s).arch = stepBits^[t] (obs s.arch) := by
    intro t
    rw [(rtl_umode_orbit_refines_runStage3 t s hPhase hPmp hStd).1,
      obs_runStage3Umode_eq_iterate hFact t]
  constructor
  · obtain ⟨i, j, hij, hj, heq⟩ := bitvec_orbit_revisits B stepBits (obs s.arch)
    exact ⟨i, j, hij, hj, by rw [hRef i, hRef j, heq]⟩
  · intro P hReach
    have hIter : ∃ t : ℕ, P (stepBits^[t] (obs s.arch)) := by
      obtain ⟨t, ht⟩ := hReach
      exact ⟨t, hRef t ▸ ht⟩
    obtain ⟨t, ht, hPt⟩ := bitvec_reachability_lt_two_pow B stepBits (obs s.arch) P hIter
    exact ⟨t, ht, (hRef t).symm ▸ hPt⟩

theorem busy_beaver_dominates_rtl_cycle_horizon :
    ∃ N : ℕ, ∀ B : ℕ, N ≤ B → 4 * 2 ^ B < BBFuelSize B := by
  have hcomp : Computable (fun B : ℕ => 4 * 2 ^ B) :=
    (Primrec.nat_mul.comp (Primrec.const 4) PhysProof.KolmogorovUncomputable.primrec_two_pow).to_comp
  exact BBFuelSize_eventually_gt (fun B => 4 * 2 ^ B) hcomp

theorem busy_beaver_dominates_soc_watchdog (watchdog : ℕ → ℕ) (hw : Computable watchdog) :
    ∃ N : ℕ, ∀ B : ℕ, N ≤ B → 4 * 2 ^ B < BBFuelSize B ∧ watchdog B < BBFuelSize B := by
  obtain ⟨N₁, hN₁⟩ := busy_beaver_dominates_rtl_cycle_horizon
  obtain ⟨N₂, hN₂⟩ := BBFuelSize_eventually_gt watchdog hw
  exact ⟨max N₁ N₂, fun B hB =>
    ⟨hN₁ B (le_trans (le_max_left _ _) hB), hN₂ B (le_trans (le_max_right _ _) hB)⟩⟩

def counterLoopRom : List (BitVec 32) :=
  [encAddi 1#5 1#5 1#12, encJalBack4]

def counterLoopBaseArch (pcVal x1Val : BitVec 64) (cyc : ℕ) : Stage3State :=
  { pc := pcVal
    regs := fun r => if r == 1#5 then x1Val else 0#64
    mem := initStage3Mem [] counterLoopRom []
    pmpcfg0 := STAGE3_PMPCFG0
    pmpaddr0 := STAGE3_PMPADDR0
    pmpaddr1 := STAGE3_PMPADDR1
    pmpaddr2 := STAGE3_PMPADDR2
    pmpaddr3 := STAGE3_PMPADDR3
    pmpaddr4 := STAGE3_PMPADDR4
    pmpaddr5 := STAGE3_PMPADDR5
    pmpaddr6 := STAGE3_PMPADDR6
    pmpaddr7 := STAGE3_PMPADDR7
    satp := 0#64
    mcycle := cyc
    mmuWalks := 0
    privMode := PRIV_U
    uartTx := []
    halted := false
    trapped := false }

def counterLoopInitArch : Stage3State :=
  counterLoopBaseArch DOMA_CODE_BASE 0#64 0

def counterLoopSoc : SocState :=
  { arch := counterLoopInitArch, pendingArch := counterLoopInitArch }

def counterLoopObs (st : Stage3State) : BitVec 3 :=
  (readReg3 st 1#5).extractLsb' 0 2 ++ (if st.pc.getLsbD 2 then 1#1 else 0#1)

def counterLoopStep (v : BitVec 3) : BitVec 3 :=
  let cnt := v.extractLsb' 1 2
  if v.getLsbD 0 then cnt ++ 0#1 else (cnt + 1#2) ++ 1#1

private theorem counterLoop_pmp_doma0 :
    pmpAllow8Range (counterLoopBaseArch DOMA_CODE_BASE 0#64 0) PRIV_U DOMA_CODE_BASE 4 PMP_X = true := by
  decide

private theorem counterLoop_pmp_doma4 :
    pmpAllow8Range (counterLoopBaseArch (DOMA_CODE_BASE + 4#64) 0#64 0) PRIV_U (DOMA_CODE_BASE + 4#64) 4 PMP_X = true := by
  decide

private theorem counterLoop_read0 :
    readU32 (initStage3Mem [] counterLoopRom []) DOMA_CODE_BASE = encAddi 1#5 1#5 1#12 := by
  decide

private theorem counterLoop_read4 :
    readU32 (initStage3Mem [] counterLoopRom []) (DOMA_CODE_BASE + 4#64) = encJalBack4 := by
  decide

private theorem counterLoop_decodeStage3_0 :
    decodeStage3 (encAddi 1#5 1#5 1#12) = .base (.addi 1#5 1#5 1#12) := by
  decide

private theorem counterLoop_decodeSoc_0 :
    decodeSoc (encAddi 1#5 1#5 1#12) = .stage3 (decodeStage3 (encAddi 1#5 1#5 1#12)) := by
  decide

private theorem counterLoop_decodeSoc_4 :
    decodeSoc encJalBack4 = .stage3 (decodeStage3 encJalBack4) := by
  decide

private theorem translateStage3_bare_ok (st : Stage3State) (va : BitVec 64) (width : ℕ)
    (acc : MemAccess)
    (hBare : (st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE) = true)
    (hPmp : pmpAllow8Range st st.privMode va width (accessToPmpMask acc) = true) :
    translateStage3 st va width acc = TransResult.ok va := by
  unfold translateStage3
  let raw : TransResult :=
    if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE then TransResult.ok va
    else if satpMode st.satp != SATP_MODE_SV39 then TransResult.accessFault
    else if !isCanonicalSv39 va then TransResult.pageFault
    else
      let mstatusSum := st.mstatus.getLsbD 18
      let l2Base : BitVec 64 := (satpPpn st.satp).zeroExtend 64 <<< 12
      let vpn2 : BitVec 64 := (va.extractLsb' 30 9).zeroExtend 64
      let pteAddr2 : BitVec 64 := l2Base + (vpn2 <<< 3)
      if !(pmpAllow8Range st PRIV_S pteAddr2 8 PMP_R && inDramRange pteAddr2 8) then TransResult.accessFault
      else
        let pte2 := readU64 st.mem pteAddr2
        if !pteValid pte2 || pteReservedRW pte2 then TransResult.pageFault
        else if pteIsLeaf pte2 then
          if (ptePpn pte2).extractLsb' 0 18 != 0#18 then TransResult.pageFault
          else if !pteAllowsHw st.privMode mstatusSum pte2 acc then TransResult.pageFault
          else TransResult.ok ((((ptePpn pte2).zeroExtend 64 <<< 12) &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64))
        else
          let l1Base : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
          let vpn1 : BitVec 64 := (va.extractLsb' 21 9).zeroExtend 64
          let pteAddr1 : BitVec 64 := l1Base + (vpn1 <<< 3)
          if !(pmpAllow8Range st PRIV_S pteAddr1 8 PMP_R && inDramRange pteAddr1 8) then TransResult.accessFault
          else
            let pte1 := readU64 st.mem pteAddr1
            if !pteValid pte1 || pteReservedRW pte1 then TransResult.pageFault
            else if pteIsLeaf pte1 then
              if (ptePpn pte1).extractLsb' 0 9 != 0#9 then TransResult.pageFault
              else if !pteAllowsHw st.privMode mstatusSum pte1 acc then TransResult.pageFault
              else TransResult.ok ((((ptePpn pte1).zeroExtend 64 <<< 12) &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64))
            else
              let l0Base : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
              let vpn0 : BitVec 64 := (va.extractLsb' 12 9).zeroExtend 64
              let pteAddr0 : BitVec 64 := l0Base + (vpn0 <<< 3)
              if !(pmpAllow8Range st PRIV_S pteAddr0 8 PMP_R && inDramRange pteAddr0 8) then TransResult.accessFault
              else
                let pte0 := readU64 st.mem pteAddr0
                if !pteValid pte0 || pteReservedRW pte0 || !pteIsLeaf pte0 then TransResult.pageFault
                else if !pteAllowsHw st.privMode mstatusSum pte0 acc then TransResult.pageFault
                else TransResult.ok ((((ptePpn pte0).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64))
  change (match raw with
    | TransResult.ok pa =>
        if pmpAllow8Range st st.privMode pa width (accessToPmpMask acc)
        then TransResult.ok pa else TransResult.accessFault
    | TransResult.pageFault => TransResult.pageFault
    | TransResult.accessFault => TransResult.accessFault) = TransResult.ok va
  have hRaw : raw = TransResult.ok va := by dsimp only [raw]; rw [hBare]; simp
  rw [hRaw]
  simp only [hPmp, ↓reduceIte]

private theorem counterLoop_translate0 (x1Val : BitVec 64) (cyc : ℕ) :
    translateStage3 (counterLoopBaseArch DOMA_CODE_BASE x1Val cyc) DOMA_CODE_BASE 4 .exec =
      .ok DOMA_CODE_BASE :=
  translateStage3_bare_ok _ _ _ _
    (show (PRIV_U == PRIV_M || satpMode 0#64 == SATP_MODE_BARE) = true by decide)
    counterLoop_pmp_doma0

private theorem counterLoop_translate4 (x1Val : BitVec 64) (cyc : ℕ) :
    translateStage3 (counterLoopBaseArch (DOMA_CODE_BASE + 4#64) x1Val cyc) (DOMA_CODE_BASE + 4#64) 4 .exec =
      .ok (DOMA_CODE_BASE + 4#64) :=
  translateStage3_bare_ok _ _ _ _
    (show (PRIV_U == PRIV_M || satpMode 0#64 == SATP_MODE_BARE) = true by decide)
    counterLoop_pmp_doma4

private theorem stepStage3WhileUmode_counterLoop_even (x1Val : BitVec 64) (cyc : ℕ) :
    stepStage3WhileUmode (counterLoopBaseArch DOMA_CODE_BASE x1Val cyc) =
      counterLoopBaseArch (DOMA_CODE_BASE + 4#64) (x1Val + 1#64) (cyc + 1) := by
  let st := counterLoopBaseArch DOMA_CODE_BASE x1Val cyc
  have hStep : stepStage3WhileUmode st = stepStage3 st := by
    unfold stepStage3WhileUmode
    change (if (PRIV_U == PRIV_U) = true then _ else _) = _
    simp
  have hBump : bumpWalk { st with mcycle := st.mcycle + 1 } =
      counterLoopBaseArch DOMA_CODE_BASE x1Val (cyc + 1) := by
    unfold bumpWalk
    change (if (PRIV_U != PRIV_M && satpMode 0#64 == SATP_MODE_SV39) = true then _ else _) = _
    rw [show (PRIV_U != PRIV_M && satpMode 0#64 == SATP_MODE_SV39) = false by decide]
    rfl
  have hH : (st.halted || st.trapped) = false := rfl
  have hPc : st.pc = DOMA_CODE_BASE := rfl
  have hMem : (counterLoopBaseArch DOMA_CODE_BASE x1Val (cyc + 1)).mem =
      initStage3Mem [] counterLoopRom [] := rfl
  have hInDram : inDramRange DOMA_CODE_BASE 4 = true := by decide
  have hSext : (1#12 : BitVec 12).signExtend 64 = 1#64 := by decide
  change stepStage3WhileUmode st = _
  rw [hStep]
  unfold stepStage3
  simp only [hH, Bool.false_eq_true, ↓reduceIte]
  rw [hBump, hPc, counterLoop_translate0 x1Val (cyc + 1)]
  simp only [hInDram, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hMem, counterLoop_read0, counterLoop_decodeStage3_0]
  dsimp only
  unfold writeReg3 readReg3
  simp only [show (1#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte,
    counterLoopBaseArch, beq_self_eq_true, hSext, Stage3State.mk.injEq, and_true, true_and]
  funext k
  by_cases hk : k == 1#5 <;> simp [hk]

private theorem stepStage3WhileUmode_counterLoop_odd (x1Val : BitVec 64) (cyc : ℕ) :
    stepStage3WhileUmode (counterLoopBaseArch (DOMA_CODE_BASE + 4#64) x1Val cyc) =
      counterLoopBaseArch DOMA_CODE_BASE x1Val (cyc + 1) := by
  let st := counterLoopBaseArch (DOMA_CODE_BASE + 4#64) x1Val cyc
  have hStep : stepStage3WhileUmode st = stepStage3 st := by
    unfold stepStage3WhileUmode
    change (if (PRIV_U == PRIV_U) = true then _ else _) = _
    simp
  have hBump : bumpWalk { st with mcycle := st.mcycle + 1 } =
      counterLoopBaseArch (DOMA_CODE_BASE + 4#64) x1Val (cyc + 1) := by
    unfold bumpWalk
    change (if (PRIV_U != PRIV_M && satpMode 0#64 == SATP_MODE_SV39) = true then _ else _) = _
    rw [show (PRIV_U != PRIV_M && satpMode 0#64 == SATP_MODE_SV39) = false by decide]
    rfl
  have hH : (st.halted || st.trapped) = false := rfl
  have hPc : st.pc = DOMA_CODE_BASE + 4#64 := rfl
  have hMem : (counterLoopBaseArch (DOMA_CODE_BASE + 4#64) x1Val (cyc + 1)).mem =
      initStage3Mem [] counterLoopRom [] := rfl
  have hInDram : inDramRange (DOMA_CODE_BASE + 4#64) 4 = true := by decide
  have hDec4 : decodeStage3 encJalBack4 = .base (.jal 0#5 (0x1FFFFC#21)) := by decide
  have hBack : (DOMA_CODE_BASE + 4#64) + (0x1FFFFC#21 : BitVec 21).signExtend 64 = DOMA_CODE_BASE := by
    decide
  change stepStage3WhileUmode st = _
  rw [hStep]
  unfold stepStage3
  simp only [hH, Bool.false_eq_true, ↓reduceIte]
  rw [hBump, hPc, counterLoop_translate4 x1Val (cyc + 1)]
  simp only [hInDram, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hMem, counterLoop_read4, hDec4]
  dsimp only
  unfold writeReg3
  simp only [beq_self_eq_true, ↓reduceIte, hBack, counterLoopBaseArch]

private theorem bitvec64_ofNat_add_one (n : ℕ) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem bitvec2_ofNat_add_one (n : ℕ) :
    BitVec.ofNat 2 n + 1#2 = BitVec.ofNat 2 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem extractLsb2_ofNat64 (n : ℕ) :
    (BitVec.ofNat 64 n).extractLsb' 0 2 = BitVec.ofNat 2 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb', BitVec.toNat_ofNat]

theorem runStage3Umode_counterLoopInit (t : ℕ) :
    runStage3Umode t counterLoopInitArch =
      if t % 2 = 0 then
        counterLoopBaseArch DOMA_CODE_BASE (BitVec.ofNat 64 (t / 2)) t
      else
        counterLoopBaseArch (DOMA_CODE_BASE + 4#64) (BitVec.ofNat 64 (t / 2 + 1)) t := by
  induction t with
  | zero =>
    rfl
  | succ k ih =>
    rw [runStage3Umode_eq_iterate, Function.iterate_succ_apply', ← runStage3Umode_eq_iterate, ih]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      simp only [hk, hk1, ↓reduceIte]
      rw [stepStage3WhileUmode_counterLoop_even, bitvec64_ofNat_add_one, hdiv]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      simp only [hk, hk1, ↓reduceIte]
      rw [stepStage3WhileUmode_counterLoop_odd, hdiv]

theorem counterLoopInit_stage3PmpActive : stage3PmpActive counterLoopInitArch :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem counterLoopInit_orbitStd : OrbitStdStage3 counterLoopInitArch := by
  unfold OrbitStdStage3
  intro k pcPa
  dsimp only
  intro _ hTr _
  rw [runStage3Umode_counterLoopInit k] at hTr ⊢
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at hTr ⊢
    change translateStage3 (counterLoopBaseArch DOMA_CODE_BASE (BitVec.ofNat 64 (k / 2)) k)
      DOMA_CODE_BASE 4 .exec = .ok pcPa at hTr
    rw [counterLoop_translate0] at hTr
    cases hTr
    change decodeSoc (readU32 (initStage3Mem [] counterLoopRom []) DOMA_CODE_BASE) =
      .stage3 (decodeStage3 (readU32 (initStage3Mem [] counterLoopRom []) DOMA_CODE_BASE))
    rw [counterLoop_read0]
    exact counterLoop_decodeSoc_0
  · simp only [hk, ↓reduceIte] at hTr ⊢
    change translateStage3 (counterLoopBaseArch (DOMA_CODE_BASE + 4#64) (BitVec.ofNat 64 (k / 2 + 1)) k)
      (DOMA_CODE_BASE + 4#64) 4 .exec = .ok pcPa at hTr
    rw [counterLoop_translate4] at hTr
    cases hTr
    change decodeSoc (readU32 (initStage3Mem [] counterLoopRom []) (DOMA_CODE_BASE + 4#64)) =
      .stage3 (decodeStage3 (readU32 (initStage3Mem [] counterLoopRom []) (DOMA_CODE_BASE + 4#64)))
    rw [counterLoop_read4]
    exact counterLoop_decodeSoc_4

private theorem counterLoopStep_even (c : BitVec 2) :
    counterLoopStep (c ++ 0#1) = (c + 1#2) ++ 1#1 := by
  revert c
  decide

private theorem counterLoopStep_odd (c : BitVec 2) :
    counterLoopStep (c ++ 1#1) = c ++ 0#1 := by
  revert c
  decide

private theorem counterLoopObs_base0 (n cyc : ℕ) :
    counterLoopObs (counterLoopBaseArch DOMA_CODE_BASE (BitVec.ofNat 64 n) cyc) =
      BitVec.ofNat 2 n ++ 0#1 := by
  have hbit : DOMA_CODE_BASE.getLsbD 2 = false := by decide
  unfold counterLoopObs readReg3
  simp only [counterLoopBaseArch, show (1#5 == 0#5) = false by decide, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte, hbit, extractLsb2_ofNat64]

private theorem counterLoopObs_base4 (n cyc : ℕ) :
    counterLoopObs (counterLoopBaseArch (DOMA_CODE_BASE + 4#64) (BitVec.ofNat 64 n) cyc) =
      BitVec.ofNat 2 n ++ 1#1 := by
  have hbit : (DOMA_CODE_BASE + 4#64).getLsbD 2 = true := by decide
  unfold counterLoopObs readReg3
  simp only [counterLoopBaseArch, show (1#5 == 0#5) = false by decide, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte, hbit, extractLsb2_ofNat64]

theorem counterLoopInit_factors :
    Stage3UmodeFactorsThrough 3 counterLoopObs counterLoopStep counterLoopInitArch := by
  intro t
  rw [runStage3Umode_counterLoopInit (t + 1), runStage3Umode_counterLoopInit t]
  by_cases ht : t % 2 = 0
  · have ht1 : (t + 1) % 2 ≠ 0 := by omega
    have hdiv : (t + 1) / 2 = t / 2 := by omega
    simp only [ht, ht1, ↓reduceIte, hdiv]
    rw [counterLoopObs_base0, counterLoopObs_base4, counterLoopStep_even, bitvec2_ofNat_add_one]
  · have ht1 : (t + 1) % 2 = 0 := by omega
    have hdiv : (t + 1) / 2 = t / 2 + 1 := by omega
    simp only [ht, ht1, ↓reduceIte, hdiv]
    rw [counterLoopObs_base4, counterLoopObs_base0, counterLoopStep_odd]

theorem counterLoopInit_pc_advances :
    (runStage3Umode 1 counterLoopInitArch).pc ≠ counterLoopInitArch.pc := by
  rw [runStage3Umode_counterLoopInit 1]
  decide

theorem counterLoopObs_step1_ne_step0 :
    counterLoopObs (runStage3Umode 1 counterLoopInitArch) ≠ counterLoopObs counterLoopInitArch := by
  rw [runStage3Umode_counterLoopInit 1]
  decide

theorem counterLoopSoc_obs_eq_iterate (t : ℕ) :
    counterLoopObs (rtlRunUmode (4 * t) counterLoopSoc).arch = counterLoopStep^[t] 0#3 := by
  have hRef := (rtl_umode_orbit_refines_runStage3 t counterLoopSoc rfl
    counterLoopInit_stage3PmpActive counterLoopInit_orbitStd).1
  rw [hRef]
  change counterLoopObs (runStage3Umode t counterLoopInitArch) = counterLoopStep^[t] 0#3
  rw [obs_runStage3Umode_eq_iterate counterLoopInit_factors t]
  have h0 : counterLoopObs counterLoopInitArch = 0#3 := by decide
  rw [h0]

theorem counterLoopSoc_tight_3bit_horizon :
    counterLoopObs (rtlRunUmode (4 * 7) counterLoopSoc).arch = 1#3 ∧
    (∀ t < 7, counterLoopObs (rtlRunUmode (4 * t) counterLoopSoc).arch ≠ 1#3) ∧
    counterLoopObs (rtlRunUmode (4 * 8) counterLoopSoc).arch =
      counterLoopObs (rtlRunUmode 0 counterLoopSoc).arch ∧
    (∀ i < 8, ∀ j < 8, i < j →
      counterLoopObs (rtlRunUmode (4 * i) counterLoopSoc).arch ≠
        counterLoopObs (rtlRunUmode (4 * j) counterLoopSoc).arch) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [counterLoopSoc_obs_eq_iterate 7]; decide
  · intro t ht
    rw [counterLoopSoc_obs_eq_iterate t]
    interval_cases t <;> decide
  · rw [counterLoopSoc_obs_eq_iterate 8, show (0 : ℕ) = 4 * 0 by rfl, counterLoopSoc_obs_eq_iterate 0]
    decide
  · intro i hi j hj hij
    rw [counterLoopSoc_obs_eq_iterate i, counterLoopSoc_obs_eq_iterate j]
    interval_cases i <;> interval_cases j <;> first | omega | decide

assert_no_sorry bitvec_orbit_revisits
assert_no_sorry bitvec_reachability_lt_two_pow
assert_no_sorry runStage3Umode_eq_iterate
assert_no_sorry runStage3Umode_add
assert_no_sorry rtlRunUmode_add
assert_no_sorry orbitStdStage3_shift
assert_no_sorry rtl_umode_orbit_refines_runStage3
assert_no_sorry obs_runStage3Umode_eq_iterate
assert_no_sorry stage3_umode_bitvec_reachability_horizon
assert_no_sorry soc_umode_bitvec_horizon_and_watchdog_bound
assert_no_sorry busy_beaver_dominates_rtl_cycle_horizon
assert_no_sorry busy_beaver_dominates_soc_watchdog
assert_no_sorry runStage3Umode_counterLoopInit
assert_no_sorry counterLoopInit_stage3PmpActive
assert_no_sorry counterLoopInit_orbitStd
assert_no_sorry counterLoopInit_factors
assert_no_sorry counterLoopInit_pc_advances
assert_no_sorry counterLoopObs_step1_ne_step0
assert_no_sorry counterLoopSoc_obs_eq_iterate
assert_no_sorry counterLoopSoc_tight_3bit_horizon

assert_pure_kernel bitvec_orbit_revisits
assert_pure_kernel bitvec_reachability_lt_two_pow
assert_pure_kernel runStage3Umode_eq_iterate
assert_pure_kernel runStage3Umode_add
assert_pure_kernel rtlRunUmode_add
assert_pure_kernel orbitStdStage3_shift
assert_pure_kernel rtl_umode_orbit_refines_runStage3
assert_pure_kernel obs_runStage3Umode_eq_iterate
assert_pure_kernel stage3_umode_bitvec_reachability_horizon
assert_pure_kernel soc_umode_bitvec_horizon_and_watchdog_bound
assert_pure_kernel busy_beaver_dominates_rtl_cycle_horizon
assert_pure_kernel busy_beaver_dominates_soc_watchdog
assert_pure_kernel runStage3Umode_counterLoopInit
assert_pure_kernel counterLoopInit_stage3PmpActive
assert_pure_kernel counterLoopInit_orbitStd
assert_pure_kernel counterLoopInit_factors
assert_pure_kernel counterLoopInit_pc_advances
assert_pure_kernel counterLoopObs_step1_ne_step0
assert_pure_kernel counterLoopSoc_obs_eq_iterate
assert_pure_kernel counterLoopSoc_tight_3bit_horizon

end PhysProof.BusyBeaverHardwareBridge
