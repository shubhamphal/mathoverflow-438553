# Spectral Gap Closure, Group Structure, and Logarithmic Sobolev Decay of the Generalized Rubik's Cube (MathOverflow 438553)

Self-contained Lean 4 and Mathlib resolution of [MathOverflow question 438553](https://mathoverflow.net/questions/438553) (*(How) does the spectral gap of the n x n Rubik's cube close with n?*, posed on January 14, 2023 by Mark S), accompanied by the AMS LaTeX paper in `paper/mathoverflow_438553.tex` (`paper/mathoverflow_438553.pdf`).

## Main Results

Let `n >= 2` and `d = floor(n / 2)`. From the `6n^2` oriented surface stickers `Sticker n` in `Z^3`, we define all six standard generalized Singmaster generating sets (fixed-center slice, fixed-center wide, and all-slice moves in the half-turn and quarter-turn metrics), the fixed-center and all-slice groups `RubikGroup n` and `allSliceRubikGroup n`, and the indistinguishable six-color Schreier space `ColorConfigs n`.

1. **Exact group and color orders and quadratic entropy area laws.** All six generating sets are symmetric and identity-free with exact sizes `18d`, `12d`, `9n`, and `6n`, and all four fixed-center sets generate `RubikGroup n` (`Mathoverflow438553.singmaster_generators_and_group_coincidence`). We prove the exact orders of `RubikGroup n`, `allSliceRubikGroup n`, and `ColorConfigs n` for all `n >= 2` (`Mathoverflow438553.rubik_group_and_color_orders`) and their quadratic surface-area-law limits `(1/4) log(24! / 2)` and `(1/4) log(24! / (4!)^6)` (`Mathoverflow438553.thermodynamic_entropy_area_law`).
2. **Exact alternating three-cycle gap and universal `Theta(1 / n)` spectral gap closure.** Identifying `gamma(H, S) = 1 - lambda_2(H, S)` (`Mathoverflow438553.cayleySpectralGap_eq_one_sub_secondEigenvalue`) and proving the exact spectral gap `3 / (k - 1)` of the uniform three-cycle walk on `A_k` for all `k >= 3` (`Mathoverflow438553.alternating_three_cycle_spectral_gap`), we prove `1 / (2484 n) <= spectralGap n <= 2 / (3 n)` for all `n >= 2` and `spectralGap n <= 2 / (9 (n - 1)) <= 1 / (3 n)` for all odd `n >= 3` (`Mathoverflow438553.spectralGap_explicit_bounds`), establishing `spectralGap n = Theta(1 / n)` and `spectralGap n -> 0` (`Mathoverflow438553.mathoverflow_438553`) together with explicit `Theta(1 / n)` bounds across all six Cayley and six-color Schreier models (`Mathoverflow438553.universal_spectral_gap_all_models`).
3. **Projective thermodynamic limits and lower-spectrum dichotomy.** Slice-deletion and central-cross-deletion epimorphisms establish monotonicity along both parity towers, `gamma_{2d + 1} <= gamma_{2d}`, and positive finite limits `0 < L_odd <= L_even` for `n gamma_n` on `RubikGroup n` and `ColorConfigs n` in HTM and QTM (`Mathoverflow438553.projective_tower_and_thermodynamic_gap_limits`), while the minimum eigenvalue equals `-1/3` identically in slice and wide HTM and `-1` identically in slice and wide QTM (`Mathoverflow438553.lower_spectrum_dichotomy`).
4. **Sharp cubic `Theta(1 / n^3)` logarithmic Sobolev closure and mixing-time bounds.** Conditional entropy tensorization and an antipodal face-normal involution pairing chiral oblique-center orbits establish `alpha_LS = Theta(1 / n^3)` on `RubikGroup n` and `ColorConfigs n` (`Mathoverflow438553.antipodal_chiral_log_sobolev_cubic_law`), alongside two-sided total-variation mixing-time bounds `n^2 / log n <= t_mix(1/4) <= O(n^3)` for all `n >= 2` and explicit thresholds `388` at `n = 15` and `489` at `n = 17` (`Mathoverflow438553.mixing_time_bounds_and_large_cubes`).

## Repository Layout

- `Mathoverflow438553.lean` (7,509 lines): complete self-contained formalization over two Mathlib imports (`44` public definitions and abbreviations, `12` exported theorems).
- `Challenge.lean` (503 lines), `Solution.lean`, and `comparator.json`: standalone problem interface and comparator specification covering all `12` exported theorems under standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `paper/mathoverflow_438553.tex` and `paper/mathoverflow_438553.pdf`: companion AMS LaTeX paper (18 pages).
- `formalization.yaml`: structured project and statement-alignment metadata for the [Palomar Registry](https://submit.palomar-registry.org/).

## Verification

```sh
lake exe cache get
lake build
```

All `12` exported theorems compile without `sorry`, `decide`, `native_decide`, heartbeat overrides, or custom axioms, depending only on `propext`, `Classical.choice`, and `Quot.sound`.

## License

Apache License 2.0 (`LICENSE`).
