# Changes from the source

Source: https://github.com/mrdouglasny/gaussian-field, commit `e28a381288f0c6cdd275f9fd84cfb1b20feea957`, Apache-2.0.

Files: 28 modified, 7 unchanged. Declarations and modules that PhysProof does not use were removed by `trim.py`.

The lists compare declaration headings (name, arguments, statement) as text. Removed declarations are not listed.

## Files with changed or added headings

### `SchwartzNuclear/HermiteFunctions.lean`
- Changed: `integral_f_xpow_gaussian_zero`, `integrable_f_mul_gaussian`

### `SchwartzNuclear/SchwartzHermiteExpansion.lean`
- Changed: `hermiteCoeff1D_linear`, `abs_hermiteCoeff1D_le_sqrt_integral_sq`, `schwartz_mul_hermite_integrable`, `hermite_series_eq_f_ae`

### `SchwartzNuclear/HermiteTensorProduct.lean`
- Changed: `schwartz_mul_hermiteBasisNd_integrable`

### `GaussianField/Construction.lean`
- Changed: `coeff_sq_summable`

### `GeneralResults/SeparatelyContMultilinear.lean`
- Changed: `multilinear_continuous_of_separatelyContinuous`, `exists_continuousMultilinear_ofSeparatelyContinuous`
