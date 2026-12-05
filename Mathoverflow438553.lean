module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

/-!
# Spectral Gap, Group Structure, and Logarithmic Sobolev Closure of the `n x n x n` Rubik's Cube

We resolve MathOverflow question 438553 (Mark S, January 14, 2023), determining the asymptotic
closing rate of the spectral gap of the generalized `n x n x n` Rubik's cube as `n` tends to
infinity. Writing `d = n / 2` (integer floor) for `n >= 2`, we prove:

1. Exact `6 * n ^ 2` surface-sticker geometry, irreflexivity, symmetry, and cardinalities of all
   six generalized Singmaster generating sets (slice half-turn `18 * d`, slice quarter-turn
   `12 * d`, wide half-turn `18 * d`, wide quarter-turn `12 * d`, all-slice half-turn `9 * n`,
   all-slice quarter-turn `6 * n`), group coincidence, exact orders of `RubikGroup n`,
   `AllSliceRubikGroup n`, and `ColorConfigs n` (addressing the 4-sticker class remark of
   Noam D. Elkies), and the surface-area-law entropy limits `(1 / 4) * log (24! / 2)` and
   `(1 / 4) * log (24! / (4!)^6)`.
2. Exact spectral gap `3 / (k - 1)` of the random 3-cycle walk on `A_k` (`k >= 3`) via elementary
   martingale projections, and sharp `Theta(1 / n)` closure across all six generator models and
   on `ColorConfigs n` (`1 / (2484 * n) <= spectralGap n <= 2 / (3 * n)` for `n >= 2`, and
   `spectralGap n <= 2 / (9 * (n - 1)) <= 1 / (3 * n)` for odd `n >= 3`).
3. Projective slice-deletion and central-cross-deletion monotonicity, cross-parity domination
   `gap(2 * d + 1) <= gap(2 * d)`, and positive finite rescaled thermodynamic limits
   `0 < L_odd <= L_even` on `RubikGroup n` and `ColorConfigs n` in both slice metrics.
4. Exact smallest eigenvalue `-1 / 3` (half-turn) and `-1` (quarter-turn) for all `n >= 2`.
5. Sharp cubic `Theta(1 / n ^ 3)` logarithmic Sobolev closure on `RubikGroup n` and
   `ColorConfigs n`, and mixing-time bounds `n ^ 2 / log n <= t_mix(1 / 4) <= O(n ^ 3)` with
   explicit thresholds `388` (`n = 15`) and `489` (`n = 17`).
-/

namespace Mathoverflow438553

/-- Center coordinate `-(n - 1) + 2 * k` of the `k`-th slice layer (`0 <= k < n`). -/
def sliceCoord (n k : ℕ) : ℤ :=
  -(n : ℤ) + 1 + 2 * (k : ℤ)

/-- Boundary facelet center in `[-n, n]^3` indexed by normal axis, sign, and grid indices. -/
def mkStickerPoint (n : ℕ) (idx : Fin 3 × Bool × Fin n × Fin n) : Fin 3 → ℤ :=
  let (a, s, u, v) := idx
  let fv : ℤ := if s then (n : ℤ) else -(n : ℤ)
  let cu : ℤ := sliceCoord n u.1
  let cv : ℤ := sliceCoord n v.1
  match a with
  | 0 => fun i => match i with | 0 => fv | 1 => cu | 2 => cv
  | 1 => fun i => match i with | 0 => cu | 1 => fv | 2 => cv
  | 2 => fun i => match i with | 0 => cu | 1 => cv | 2 => fv

/-- Finite set of all `6 * n ^ 2` boundary sticker centers of the `n x n x n` cube. -/
def stickerFinset (n : ℕ) : Finset (Fin 3 → ℤ) :=
  Finset.univ.image (mkStickerPoint n)

/-- Type of oriented surface stickers of the `n x n x n` Rubik's cube. -/
abbrev Sticker (n : ℕ) : Type :=
  {p : Fin 3 → ℤ // p ∈ stickerFinset n}

/-- Quarter-turn rotation of `Z^3` around coordinate axis `a`. -/
def axisRot (a : Fin 3) (p : Fin 3 → ℤ) : Fin 3 → ℤ :=
  match a with
  | 0 => fun i => match i with | 0 => p 0 | 1 => -p 2 | 2 => p 1
  | 1 => fun i => match i with | 0 => p 2 | 1 => p 1 | 2 => -p 0
  | 2 => fun i => match i with | 0 => -p 1 | 1 => p 0 | 2 => p 2

/-- Boolean test for membership of `p` in the `k`-th slice perpendicular to axis `a`. -/
def inSliceLayer (n : ℕ) (a : Fin 3) (k : Fin n) (p : Fin 3 → ℤ) : Bool :=
  (p a == sliceCoord n k.1) || (k.1 == 0 && p a == -(n : ℤ)) ||
    (k.1 + 1 == n && p a == (n : ℤ))

/-- Action of the fundamental quarter-turn of slice `(a, k)` on boundary points. -/
def sliceTurnFun (n : ℕ) (a : Fin 3) (k : Fin n) (p : Fin 3 → ℤ) : Fin 3 → ℤ :=
  if inSliceLayer n a k p then axisRot a p else p

/-- Predicate characterizing the permutation of `Sticker n` induced by slice `(a, k)`. -/
def IsSliceTurn (n : ℕ) (a : Fin 3) (k : Fin n) (g : Equiv.Perm (Sticker n)) : Prop :=
  ∀ s : Sticker n, (g s).1 = sliceTurnFun n a k s.1

/-- Boolean test for membership of `p` in the outer block of `w` slices on `(a, side)`. -/
def inWideBlock (n : ℕ) (a : Fin 3) (side : Bool) (w : ℕ) (p : Fin 3 → ℤ) : Bool :=
  (List.finRange n).any fun k =>
    (if side then Nat.ble n (k.1 + w) else Nat.ble (k.1 + 1) w) && inSliceLayer n a k p

/-- Predicate characterizing the wide quarter-turn of depth `w` on face `(a, side)`. -/
def IsWideTurn (n : ℕ) (a : Fin 3) (side : Bool) (w : ℕ)
    (g : Equiv.Perm (Sticker n)) : Prop :=
  ∀ s : Sticker n, (g s).1 = if inWideBlock n a side w s.1 then axisRot a s.1 else s.1

/-- Fixed-center slice half-turn-metric Singmaster generators (`18 * (n / 2)` moves). -/
def singmasterGens (n : ℕ) : Set (Equiv.Perm (Sticker n)) :=
  {g | ∃ (a : Fin 3) (k : Fin n) (e : ℕ) (σ : Equiv.Perm (Sticker n)),
    2 * k.1 + 1 ≠ n ∧ 1 ≤ e ∧ e ≤ 3 ∧ IsSliceTurn n a k σ ∧ g = σ ^ e}

/-- Fixed-center slice quarter-turn-metric Singmaster generators (`12 * (n / 2)` moves). -/
def sliceQuarterGens (n : ℕ) : Set (Equiv.Perm (Sticker n)) :=
  {g | ∃ (a : Fin 3) (k : Fin n) (e : ℕ) (σ : Equiv.Perm (Sticker n)),
    2 * k.1 + 1 ≠ n ∧ (e = 1 ∨ e = 3) ∧ IsSliceTurn n a k σ ∧ g = σ ^ e}

/-- Fixed-center wide half-turn-metric Singmaster generators (`18 * (n / 2)` moves). -/
def wideGens (n : ℕ) : Set (Equiv.Perm (Sticker n)) :=
  {g | ∃ (a : Fin 3) (side : Bool) (w e : ℕ) (σ : Equiv.Perm (Sticker n)),
    1 ≤ w ∧ w ≤ n / 2 ∧ 1 ≤ e ∧ e ≤ 3 ∧ IsWideTurn n a side w σ ∧ g = σ ^ e}

/-- Fixed-center wide quarter-turn-metric Singmaster generators (`12 * (n / 2)` moves). -/
def wideQuarterGens (n : ℕ) : Set (Equiv.Perm (Sticker n)) :=
  {g | ∃ (a : Fin 3) (side : Bool) (w e : ℕ) (σ : Equiv.Perm (Sticker n)),
    1 ≤ w ∧ w ≤ n / 2 ∧ (e = 1 ∨ e = 3) ∧ IsWideTurn n a side w σ ∧ g = σ ^ e}

/-- All-slice half-turn-metric Singmaster generators (`9 * n` moves, including central slices). -/
def allSliceGens (n : ℕ) : Set (Equiv.Perm (Sticker n)) :=
  {g | ∃ (a : Fin 3) (k : Fin n) (e : ℕ) (σ : Equiv.Perm (Sticker n)),
    1 ≤ e ∧ e ≤ 3 ∧ IsSliceTurn n a k σ ∧ g = σ ^ e}

/-- All-slice quarter-turn-metric Singmaster generators (`6 * n` moves). -/
def allSliceQuarterGens (n : ℕ) : Set (Equiv.Perm (Sticker n)) :=
  {g | ∃ (a : Fin 3) (k : Fin n) (e : ℕ) (σ : Equiv.Perm (Sticker n)),
    (e = 1 ∨ e = 3) ∧ IsSliceTurn n a k σ ∧ g = σ ^ e}

/-- The generalized `n x n x n` Rubik's cube group generated by `singmasterGens n`. -/
def RubikGroup (n : ℕ) : Subgroup (Equiv.Perm (Sticker n)) :=
  Subgroup.closure (singmasterGens n)

/-- The all-slice `n x n x n` Rubik's cube group generated by `allSliceGens n`. -/
def AllSliceRubikGroup (n : ℕ) : Subgroup (Equiv.Perm (Sticker n)) :=
  Subgroup.closure (allSliceGens n)

/-- Face color in `Fin 6` determined by which boundary plane `p_a = +- n` contains `p`. -/
def faceColor (n : ℕ) (p : Fin 3 → ℤ) : Fin 6 :=
  if p 0 = -(n : ℤ) then 0
  else if p 0 = (n : ℤ) then 1
  else if p 1 = -(n : ℤ) then 2
  else if p 1 = (n : ℤ) then 3
  else if p 2 = -(n : ℤ) then 4
  else 5

/-- Monochromatic-face solved 6-coloring of `Sticker n`. -/
def solvedColoring (n : ℕ) : Sticker n → Fin 6 :=
  fun s => faceColor n s.1

/-- Right Schreier action of a sticker permutation `g` on 6-colorings of `Sticker n`. -/
def colorStep (n : ℕ) (c : Sticker n → Fin 6) (g : Equiv.Perm (Sticker n)) :
    Sticker n → Fin 6 :=
  fun s => c (g s)

/-- Reachable indistinguishable 6-color configurations of the `n x n x n` Rubik's cube. -/
def ColorConfigs (n : ℕ) : Set (Sticker n → Fin 6) :=
  {c | ∃ g ∈ RubikGroup n, colorStep n (solvedColoring n) g = c}

/-- Normalized adjacency operator `(A f)(g) = |S|^{-1} sum_{s in S} f(g * s)` on `Cay(H, S)`. -/
noncomputable def cayleyAdjOp (n : ℕ) (S : Set (Equiv.Perm (Sticker n)))
    (f : Equiv.Perm (Sticker n) → ℝ) (g : Equiv.Perm (Sticker n)) : ℝ :=
  (Nat.card S : ℝ)⁻¹ * ∑ᶠ s : S, f (g * s.1)

/-- Normalized Dirichlet form `(2 |S| |H|)^{-1} sum_{s, g} (f(g) - f(g s))^2` on `Cay(H, S)`. -/
noncomputable def cayleyDirichlet (n : ℕ) (H : Subgroup (Equiv.Perm (Sticker n)))
    (S : Set (Equiv.Perm (Sticker n))) (f : Equiv.Perm (Sticker n) → ℝ) : ℝ :=
  ((2 : ℝ) * (Nat.card S : ℝ) * (Nat.card H : ℝ))⁻¹ *
    ∑ᶠ s : S, ∑ᶠ g : H, (f g.1 - f (g.1 * s.1)) ^ 2

/-- Second moment `|H|^{-1} sum_{g in H} f(g)^2` under the uniform law on `H`. -/
noncomputable def cayleySecondMoment (n : ℕ) (H : Subgroup (Equiv.Perm (Sticker n)))
    (f : Equiv.Perm (Sticker n) → ℝ) : ℝ :=
  (Nat.card H : ℝ)⁻¹ * ∑ᶠ g : H, f g.1 ^ 2

/-- Second largest eigenvalue `lambda_2` of the normalized adjacency operator on `Cay(H, S)`. -/
noncomputable def cayleySecondEigenvalue (n : ℕ) (H : Subgroup (Equiv.Perm (Sticker n)))
    (S : Set (Equiv.Perm (Sticker n))) : ℝ :=
  sSup {r : ℝ | ∃ f : Equiv.Perm (Sticker n) → ℝ,
    (∑ᶠ g : H, f g.1 = 0) ∧ (∃ g : H, f g.1 ≠ 0) ∧
    r = ((Nat.card H : ℝ)⁻¹ * ∑ᶠ g : H, f g.1 * cayleyAdjOp n S f g.1) /
      cayleySecondMoment n H f}

/-- Spectral gap `1 - lambda_2` of the normalized adjacency operator on `Cay(H, S)`. -/
noncomputable def cayleySpectralGap (n : ℕ) (H : Subgroup (Equiv.Perm (Sticker n)))
    (S : Set (Equiv.Perm (Sticker n))) : ℝ :=
  sInf {r : ℝ | ∃ f : Equiv.Perm (Sticker n) → ℝ,
    (∑ᶠ g : H, f g.1 = 0) ∧ (∃ g : H, f g.1 ≠ 0) ∧
    r = cayleyDirichlet n H S f / cayleySecondMoment n H f}

/-- Spectral gap of the `n x n x n` Rubik's cube Cayley graph under `singmasterGens n`. -/
noncomputable def spectralGap (n : ℕ) : ℝ :=
  cayleySpectralGap n (RubikGroup n) (singmasterGens n)

/-- Smallest eigenvalue `lambda_min` of the normalized adjacency operator on `Cay(H, S)`. -/
noncomputable def cayleyMinEigenvalue (n : ℕ) (H : Subgroup (Equiv.Perm (Sticker n)))
    (S : Set (Equiv.Perm (Sticker n))) : ℝ :=
  sInf {r : ℝ | ∃ f : Equiv.Perm (Sticker n) → ℝ,
    (∃ g : H, f g.1 ≠ 0) ∧
    r = ((Nat.card H : ℝ)⁻¹ * ∑ᶠ g : H, f g.1 * cayleyAdjOp n S f g.1) /
      cayleySecondMoment n H f}

/-- Normalized Dirichlet form of the Schreier random walk generated by `S` on `ColorConfigs n`. -/
noncomputable def colorDirichlet (n : ℕ) (S : Set (Equiv.Perm (Sticker n)))
    (F : (Sticker n → Fin 6) → ℝ) : ℝ :=
  ((2 : ℝ) * (Nat.card S : ℝ) * (Nat.card (ColorConfigs n) : ℝ))⁻¹ *
    ∑ᶠ s : S, ∑ᶠ c : ColorConfigs n, (F c.1 - F (colorStep n c.1 s.1)) ^ 2

/-- Uniform second moment `|Col_n|^{-1} sum_{c in Col_n} F(c)^2` on `ColorConfigs n`. -/
noncomputable def colorSecondMoment (n : ℕ) (F : (Sticker n → Fin 6) → ℝ) : ℝ :=
  (Nat.card (ColorConfigs n) : ℝ)⁻¹ * ∑ᶠ c : ColorConfigs n, F c.1 ^ 2

/-- Spectral gap of the normalized Schreier walk generated by `S` on `ColorConfigs n`. -/
noncomputable def colorSpectralGap (n : ℕ) (S : Set (Equiv.Perm (Sticker n))) : ℝ :=
  sInf {r : ℝ | ∃ F : (Sticker n → Fin 6) → ℝ,
    (∑ᶠ c : ColorConfigs n, F c.1 = 0) ∧ (∃ c : ColorConfigs n, F c.1 ≠ 0) ∧
    r = colorDirichlet n S F / colorSecondMoment n F}

/-- Smallest eigenvalue of the normalized Schreier walk generated by `S` on `ColorConfigs n`. -/
noncomputable def colorMinEigenvalue (n : ℕ) (S : Set (Equiv.Perm (Sticker n))) : ℝ :=
  sInf {r : ℝ | ∃ F : (Sticker n → Fin 6) → ℝ,
    (∃ c : ColorConfigs n, F c.1 ≠ 0) ∧
    r = (((Nat.card (ColorConfigs n) : ℝ) * (Nat.card S : ℝ))⁻¹ *
      ∑ᶠ c : ColorConfigs n, ∑ᶠ s : S, F c.1 * F (colorStep n c.1 s.1)) /
      colorSecondMoment n F}

/-- Entropy functional `Ent_pi(f^2) = E_pi[f^2 log(f^2 / E_pi[f^2])]` under uniform law on `H`. -/
noncomputable def cayleyEntropy (n : ℕ) (H : Subgroup (Equiv.Perm (Sticker n)))
    (f : Equiv.Perm (Sticker n) → ℝ) : ℝ :=
  (Nat.card H : ℝ)⁻¹ * ∑ᶠ g : H, f g.1 ^ 2 * Real.log (f g.1 ^ 2 / cayleySecondMoment n H f)

/-- Logarithmic Sobolev constant `inf {E(f, f) / Ent_pi(f^2) : Ent_pi(f^2) > 0}` on `Cay(H, S)`. -/
noncomputable def cayleyLogSobolev (n : ℕ) (H : Subgroup (Equiv.Perm (Sticker n)))
    (S : Set (Equiv.Perm (Sticker n))) : ℝ :=
  sInf {r : ℝ | ∃ f : Equiv.Perm (Sticker n) → ℝ,
    0 < cayleyEntropy n H f ∧ r = cayleyDirichlet n H S f / cayleyEntropy n H f}

/-- Entropy functional `Ent_pi(F^2)` under the uniform law on `ColorConfigs n`. -/
noncomputable def colorEntropy (n : ℕ) (F : (Sticker n → Fin 6) → ℝ) : ℝ :=
  (Nat.card (ColorConfigs n) : ℝ)⁻¹ *
    ∑ᶠ c : ColorConfigs n, F c.1 ^ 2 * Real.log (F c.1 ^ 2 / colorSecondMoment n F)

/-- Logarithmic Sobolev constant `inf {E(F, F) / Ent_pi(F^2) : Ent_pi(F^2) > 0}` on `Col_n`. -/
noncomputable def colorLogSobolev (n : ℕ) (S : Set (Equiv.Perm (Sticker n))) : ℝ :=
  sInf {r : ℝ | ∃ F : (Sticker n → Fin 6) → ℝ,
    0 < colorEntropy n F ∧ r = colorDirichlet n S F / colorEntropy n F}

/-- Law after `t` steps of the non-lazy uniform random walk on `Cay(H, S)` started at `1`. -/
noncomputable def cayleyWalkLaw (n : ℕ) (S : Set (Equiv.Perm (Sticker n))) :
    ℕ → Equiv.Perm (Sticker n) → ℝ
  | 0, g => if g = 1 then 1 else 0
  | t + 1, g => (Nat.card S : ℝ)⁻¹ * ∑ᶠ s : S, cayleyWalkLaw n S t (g * s.1⁻¹)

/-- Total-variation distance from uniformity after `t` steps of the walk on `Cay(H, S)`. -/
noncomputable def cayleyTVDist (n : ℕ) (H : Subgroup (Equiv.Perm (Sticker n)))
    (S : Set (Equiv.Perm (Sticker n))) (t : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ᶠ g : H, |cayleyWalkLaw n S t g.1 - (Nat.card H : ℝ)⁻¹|

/-- Total-variation mixing time `min {t : d_TV(t) <= eps}` of the non-lazy walk on `Cay(H, S)`. -/
noncomputable def cayleyMixingTime (n : ℕ) (H : Subgroup (Equiv.Perm (Sticker n)))
    (S : Set (Equiv.Perm (Sticker n))) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | cayleyTVDist n H S t ≤ ε}

/-- Law after `t` steps of the non-lazy uniform Schreier walk on `ColorConfigs n`. -/
noncomputable def colorWalkLaw (n : ℕ) (S : Set (Equiv.Perm (Sticker n))) :
    ℕ → (Sticker n → Fin 6) → ℝ
  | 0, c => if c = solvedColoring n then 1 else 0
  | t + 1, c => (Nat.card S : ℝ)⁻¹ * ∑ᶠ s : S, colorWalkLaw n S t (colorStep n c s.1⁻¹)

/-- Total-variation distance from uniformity after `t` steps on `ColorConfigs n`. -/
noncomputable def colorTVDist (n : ℕ) (S : Set (Equiv.Perm (Sticker n))) (t : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ᶠ c : ColorConfigs n,
    |colorWalkLaw n S t c.1 - (Nat.card (ColorConfigs n) : ℝ)⁻¹|

/-- Total-variation mixing time `min {t : d_TV(t) <= eps}` of the walk on `ColorConfigs n`. -/
noncomputable def colorMixingTime (n : ℕ) (S : Set (Equiv.Perm (Sticker n))) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | colorTVDist n S t ≤ ε}

/-- The set of all 3-cycles in `Equiv.Perm (Fin k)`. -/
def threeCycleSet (k : ℕ) : Set (Equiv.Perm (Fin k)) :=
  {c | ∃ a b d : Fin k, a ≠ b ∧ b ≠ d ∧ a ≠ d ∧
    c = Equiv.swap a b * Equiv.swap b d}

/-! ### Section 1. General Finite-Group Spectral, Entropy, Log-Sobolev, and Mixing Machinery -/
private abbrev c1_S := threeCycleSet
private abbrev c1_0 := solvedColoring
private abbrev c1_K := colorStep
private abbrev c1_ml {a b c : ℝ} := mul_le_mul_of_nonneg_left (a := a) (b := b) (c := c)
private abbrev c1_mr {a b c : ℝ} := mul_le_mul_of_nonneg_right (a := a) (b := b) (c := c)
private abbrev c1_sa {α β} [AddCommMonoid β] {s : Finset α} {f g : α → β} :=
 Finset.sum_add_distrib (s := s) (f := f) (g := g)
private abbrev c1_ss {α β} [AddCommGroup β] {s : Finset α} {f g : α → β} :=
 Finset.sum_sub_distrib (s := s) (f := f) (g := g)
private lemma c1_sr {α β} [AddCommMonoid β] {s : Finset α} {f g : α → β} (h : ∀ x ∈ s, f x = g x) :
 ∑ x ∈ s, f x = ∑ x ∈ s, g x := Finset.sum_congr rfl h
private abbrev c1_m1 {α} {s : Finset α} {p} [DecidablePred p] {a} :=
 (Finset.mem_filter (s := s) (p := p) (a := a)).mp
private lemma c1_cp {k : ℕ} (h : 0 < k) : (0 : ℝ) < k := Nat.cast_pos.mpr h
private lemma c1_sc {α} {s : Finset α} {x : ℝ} : ∑ _ ∈ s, x = s.card * x := by simp
private lemma c1_sn {α} (s : Finset α) (f : α → ℝ) : 0 ≤ ∑ x ∈ s, f x ^ 2 :=
 Finset.sum_nonneg fun _ _ => sq_nonneg _
private abbrev c1_ff {α} [Fintype α] (f : α → ℝ) := finsum_eq_sum_of_fintype f
private abbrev c1_ci {α β} [DecidableEq β] {f : α → β} (s : Finset α) :=
 Finset.card_image_of_injective (f := f) s
private abbrev c1_il {a : ℝ} (h : a ≠ 0) := inv_mul_cancel_left₀ h
private abbrev c1_P (n) := Equiv.Perm (Sticker n)
private abbrev c1_A (k) := alternatingGroup (Fin k)
private abbrev c1_R (n) := RubikGroup n
private abbrev c1_C (n) := ColorConfigs n
private lemma c1_nf (α) [Finite α] : Nonempty (Fintype α) := ⟨Fintype.ofFinite α⟩
private lemma c1_nd (α) : Nonempty (DecidableEq α) := ⟨Classical.decEq α⟩
private lemma c1_mt {α} {A : Set α} [Fintype A] {x} : x ∈ A.toFinset ↔ x ∈ A :=
 Set.mem_toFinset
private lemma finsum_subtype_eq_sum {α : Type} (A : Set α) [Fintype A] (φ : α → ℝ) : (∑ᶠ x : A, φ
 x.1) = ∑ x ∈ A.toFinset, φ x := by
 rw [c1_ff];exact Finset.sum_bij (fun x _ => x.1) (fun x _ => c1_mt.mpr x.2)
  (fun _ _ _ _ => Subtype.ext) (fun y h => ⟨⟨y,c1_mt.mp h⟩,Finset.mem_univ _,rfl⟩)
  fun _ _ => rfl
private abbrev c1_fs {α : Type} (A : Set α) [Fintype A] := finsum_subtype_eq_sum A
private lemma c1_fg {G : Type} [Group G] (H : Subgroup G) [Fintype (H : Set G)] (φ : G → ℝ) :
 (∑ᶠ g : H, φ g.1) = ∑ g ∈ (H : Set G).toFinset, φ g := finsum_subtype_eq_sum _ φ
private lemma c1_nc {α} (A : Set α) [Fintype A] : Nat.card A = A.toFinset.card :=
 Nat.card_eq_fintype_card.trans (Set.toFinset_card A).symm
private lemma natCard_subgroup_eq {G : Type} [Group G] (H : Subgroup G) [Fintype (H : Set G)] :
 Nat.card H = (H : Set G).toFinset.card := c1_nc (H : Set G)
private abbrev c1_ns {G : Type} [Group G] (H : Subgroup G) [Fintype (H : Set G)] :=
 natCard_subgroup_eq H
private lemma sum_sq_pos_of_exists {α : Type*} (s : Finset α) (f : α → ℝ) (h : ∃ x ∈ s, f x ≠ 0) : 0
 < ∑ x ∈ s, f x ^ 2 :=
 let ⟨x, m, e⟩ := h; Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, m, sq_pos_of_ne_zero e⟩
private lemma exists_zero_mean_ne_zero {α : Type*} (s : Finset α) (hs : 2 ≤ s.card) : ∃ f : α → ℝ,
 (∑ x ∈ s, f x = 0) ∧ ∃ x ∈ s, f x ≠ 0 := by
 classical
 obtain ⟨a,ha,b,hb,h⟩:=Finset.one_lt_card.mp (by omega : 1 < s.card)
 exact ⟨fun x => (if x=a then 1 else 0) - if x=b then 1 else 0,
  by rw [c1_ss];simp [ha,hb],a,ha,by simp [h]⟩
private lemma c1_rm {G} [Group G] (H : Subgroup G) [Fintype (H : Set G)] {s} (hs : s ∈ H) (φ : G →
 ℝ) : ∑ g ∈ (H : Set G).toFinset, φ (g * s) = ∑ g ∈ (H : Set G).toFinset, φ g :=
 Finset.sum_bij (fun g _ => g * s)
  (fun _ h => c1_mt.mpr (mul_mem (c1_mt.mp h) hs))
  (fun _ _ _ _ => mul_right_cancel) (fun y h => ⟨y * s⁻¹, c1_mt.mpr (mul_mem (c1_mt.mp h)
   (inv_mem hs)), by simp⟩)
  fun _ _ => rfl
private lemma c1_bi {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β) (π : α → β)
 (hm : ∀ x ∈ s, π x ∈ t) {k : ℝ} (hk : k ≠ 0) (hc : ∀ b ∈ t, ∑ _ ∈ s.filter (π · = b), 1 = k)
 (w : β → ℝ) : (s.card : ℝ)⁻¹ * (∑ x ∈ s, w (π x)) = (t.card : ℝ)⁻¹ * ∑ b ∈ t, w b := by
 open Finset in
 have f (u : _ → ℝ) : ∑ x ∈ s,u (π x)=k * ∑ b ∈ t,u b:=by
  rw [← sum_fiberwise_of_maps_to hm,mul_sum];refine c1_sr fun b h => ?_
  rw [c1_sr (g:=fun _ => u b) fun _ q => by rw [(c1_m1 q).2], ← hc b h,sum_mul];simp
 have e:=f fun _ => 1;simp only [c1_sc,mul_one] at e
 rw [e,f w,mul_inv,mul_comm k⁻¹, mul_assoc,c1_il hk]
private lemma dirichlet_eq_inner_of_symm {G : Type*} [Group G] (H : Subgroup G) [Fintype (H : Set
 G)] (S : Finset G) (hSH : ∀ s ∈ S, s ∈ H) (f : G → ℝ) : (2 : ℝ)⁻¹ * ∑ s ∈ S, ∑ g ∈ (H : Set
 G).toFinset, (f g - f (g * s)) ^ 2 = (S.card : ℝ) * (∑ g ∈ (H : Set G).toFinset, f g ^ 2) - ∑ s ∈
 S, ∑ g ∈ (H : Set G).toFinset, f g * f (g * s) := by
 open Finset in
 rw [c1_sr fun s hs => show ∑ g ∈ _,(f g - f (g*s)) ^ 2 =
   2*(∑ g ∈ _,f g ^ 2) - 2 * ∑ g ∈ _,f g*f (g*s) by
  simp_rw [sub_sq,c1_sa,c1_ss,mul_assoc, ← mul_sum,
   c1_rm H (hSH s hs) (f · ^ 2)];ring1,c1_ss,c1_sc, ← mul_sum]
 ring1
private lemma c1_sp {G : Type} [Group G] (M : Subgroup G) [Fintype (M : Set G)] :
 0 < (M : Set G).toFinset.card ∧ (0 : ℝ) < Nat.card M :=
 have h := Finset.card_pos.mpr ⟨1, c1_mt.mpr (one_mem _)⟩
 ⟨h, c1_ns M ▸ c1_cp h⟩
private lemma c1_sm {n} (H : Subgroup (c1_P n)) [Fintype (H : Set (c1_P n))] (f) :
 cayleySecondMoment n H f = (Nat.card H : ℝ)⁻¹ * ∑ g ∈ (H : Set (c1_P n)).toFinset, f g ^ 2 :=
 congrArg (_ * ·) (c1_fg H (f · ^ 2))
private lemma c1_dn {n} (H S f) : 0 ≤ cayleyDirichlet n H S f := by
 classical
 simp only [cayleyDirichlet,c1_ff];exact mul_nonneg (by positivity)
  (Finset.sum_nonneg fun (s : S) _ => c1_sn _ fun g : H => f g.1 - f (g.1*s.1))
private lemma c1_gb {n} (H : Subgroup (c1_P n)) (S) : BddBelow {r | ∃ f, (∑ᶠ g : H, f g.1 = 0) ∧
 (∃ g : H, f g.1 ≠ 0) ∧ r = cayleyDirichlet n H S f / cayleySecondMoment n H f} := ⟨0, by
 classical
 rintro _ ⟨f, _, _, rfl⟩; rw [c1_sm]; exact div_nonneg (c1_dn H S f)
  (mul_nonneg (by positivity) (c1_sn _ _))⟩
private lemma c1_aj {n} (H : Subgroup (c1_P n)) [Fintype (H : Set (c1_P n))] (S : Set (c1_P n))
 [Fintype S] (f) : (∑ᶠ g : H, f g.1 * cayleyAdjOp n S f g.1) = (Nat.card S : ℝ)⁻¹ * ∑ s ∈
 S.toFinset, ∑ g ∈ (H : Set (c1_P n)).toFinset, f g * f (g * s) := by
 simp_rw [c1_fg H fun g => f g*cayleyAdjOp n S f g,cayleyAdjOp,fun g =>
  c1_fs S (f <| g * ·),mul_left_comm (f _), ← Finset.mul_sum,Finset.mul_sum]
 rw [Finset.sum_comm]
private lemma c1_ry {n} (H : Subgroup (c1_P n)) [Fintype (H : Set (c1_P n))] (S : Set (c1_P n))
 [Fintype S] (hH : (0 : ℝ) < Nat.card H) (f) : cayleyDirichlet n H S f / cayleySecondMoment n H f =
 (2⁻¹ * ∑ s ∈ S.toFinset, ∑ g ∈ (H : Set (c1_P n)).toFinset, (f g - f (g * s)) ^ 2) / (Nat.card S *
 ∑ g ∈ (H : Set (c1_P n)).toFinset, f g ^ 2) := by
 simp_rw [cayleyDirichlet,c1_fs S fun s => ∑ᶠ g : H,(f g.1 - f (g.1*s)) ^ 2,
  fun s => c1_fg H fun g => (f g - f (g*s)) ^ 2,c1_sm];have:=hH.ne'; field_simp
private lemma cayleySpectralGap_ge_of_unnorm (n : ℕ) (H : Subgroup (Equiv.Perm (Sticker n)))
 [Fintype (H : Set (Equiv.Perm (Sticker n)))] (S : Set (Equiv.Perm (Sticker n))) [Fintype S] (hH : 2
 ≤ Nat.card H) (hS : 0 < Nat.card S) {Γ : ℝ} (hbound : ∀ f : Equiv.Perm (Sticker n) → ℝ, (∑ g ∈ (H :
 Set (Equiv.Perm (Sticker n))).toFinset, f g = 0) → Γ * (∑ g ∈ (H : Set (Equiv.Perm (Sticker
 n))).toFinset, f g ^ 2) ≤ (2 : ℝ)⁻¹ * ∑ s ∈ S.toFinset, ∑ g ∈ (H : Set (Equiv.Perm (Sticker
 n))).toFinset, (f g - f (g * s)) ^ 2) : Γ / (Nat.card S : ℝ) ≤ cayleySpectralGap n H S := by
 obtain ⟨f,h0,g,hg,hn⟩:=exists_zero_mean_ne_zero (H : Set (c1_P n)).toFinset
  (by rwa [← c1_ns H])
 refine le_csInf ⟨_,f,by rwa [c1_fg H],⟨⟨g,c1_mt.mp hg⟩,hn⟩,rfl⟩ fun _ ⟨f,h,⟨x,e⟩,r⟩ =>
  ?_
 have p : (0 : ℝ) < Nat.card S:=c1_cp hS;rw [r,c1_ry H S (c1_sp H).2 f,
  div_le_div_iff₀ p (mul_pos p (sum_sq_pos_of_exists _ f ⟨_,c1_mt.mpr x.2,e⟩))]
 linarith [c1_mr (hbound f (by rwa [← c1_fg H])) p.le]
private lemma cayleySpectralGap_le_of_witness (n : ℕ) (H : Subgroup (Equiv.Perm (Sticker n)))
 [Fintype (H : Set (Equiv.Perm (Sticker n)))] (S : Set (Equiv.Perm (Sticker n))) [Fintype S] (hS : 0
 < Nat.card S) (f : Equiv.Perm (Sticker n) → ℝ) (hfsum : ∑ g ∈ (H : Set (Equiv.Perm (Sticker
 n))).toFinset, f g = 0) (hfne : ∃ g ∈ (H : Set (Equiv.Perm (Sticker n))).toFinset, f g ≠ 0) {Γ : ℝ}
 (hub : (2 : ℝ)⁻¹ * (∑ s ∈ S.toFinset, ∑ g ∈ (H : Set (Equiv.Perm (Sticker n))).toFinset, (f g - f
 (g * s)) ^ 2) ≤ Γ * (∑ g ∈ (H : Set (Equiv.Perm (Sticker n))).toFinset, f g ^ 2)) :
 cayleySpectralGap n H S ≤ Γ / (Nat.card S : ℝ) := by
 have q:=sum_sq_pos_of_exists _ f hfne;rcases hfne with ⟨x,m,e⟩
 have p : (0 : ℝ) < Nat.card S:=c1_cp hS
 refine (csInf_le (c1_gb H S) ⟨f,by rwa [c1_fg H],⟨⟨x,c1_mt.mp m⟩,e⟩,rfl⟩).trans ?_
 rw [c1_ry H S (c1_sp H).2 f,div_le_div_iff₀ (mul_pos p q) p];linarith [c1_mr hub p.le]
/-- Variational equivalence `cayleySpectralGap = 1 - cayleySecondEigenvalue` for any symmetric
nonempty subset `S` of a nontrivial subgroup `H`. -/
theorem cayleySpectralGap_eq_one_sub_secondEigenvalue (n : ℕ)
    (H : Subgroup (Equiv.Perm (Sticker n))) (S : Set (Equiv.Perm (Sticker n)))
    (hH : 2 ≤ Nat.card H) (hS : S.Nonempty) (hSH : S ⊆ (H : Set (Equiv.Perm (Sticker n))))
    (hSym : ∀ s ∈ S, s⁻¹ ∈ S) :
    cayleySpectralGap n H S = 1 - cayleySecondEigenvalue n H S := by
 cases c1_nf (H : Set (c1_P n)); cases c1_nf S; classical
 have _ := hSym; rcases hS with ⟨s, hs⟩
 have X : (0 : ℝ) < Nat.card S := c1_nc S ▸ c1_cp (Finset.card_pos.mpr ⟨s, c1_mt.mpr hs⟩)
 have Y := (c1_sp H).2
 let R (f) := ((Nat.card H : ℝ)⁻¹ * ∑ᶠ g : H, f g.1 * cayleyAdjOp n S f g.1) /
  cayleySecondMoment n H f
 have D (f) (hn : ∃ g : H, f g.1 ≠ 0) :
   cayleyDirichlet n H S f / cayleySecondMoment n H f = 1 - R f := by
  rcases hn with ⟨g, hg⟩; have := (sum_sq_pos_of_exists _ f ⟨_, c1_mt.mpr g.2, hg⟩).ne'
  rw [c1_ry H S Y f, dirichlet_eq_inner_of_symm H _ (fun _ h => hSH (c1_mt.mp h)) f, ← c1_nc S]
  dsimp only [R]; rw [c1_aj, c1_sm]; have := Y.ne'; have := X.ne'; field_simp
 let A := {r | ∃ f, (∑ᶠ g : H, f g.1 = 0) ∧ (∃ g : H, f g.1 ≠ 0) ∧ r = R f}
 obtain ⟨f, h0, g, hg, hn⟩ := exists_zero_mean_ne_zero (H : Set (c1_P n)).toFinset
  (by rwa [← c1_ns H])
 have ne : A.Nonempty := ⟨_, f, by rwa [c1_fg H], ⟨⟨g, c1_mt.mp hg⟩, hn⟩, rfl⟩
 have E : BddAbove A := ⟨1, fun _ ⟨f, _, m, e⟩ => by
  rw [e, ← sub_nonneg, ← D f m, c1_sm]; exact div_nonneg (c1_dn H S f)
   (mul_nonneg (by positivity) (c1_sn _ _))⟩
 have L : ∀ y ∈ (1 - ·) '' A, 1 - sSup A ≤ y := by
  rintro _ ⟨_, m, rfl⟩; exact sub_le_sub_left (le_csSup E m) 1
 change _ = 1 - sSup A
 rw [show cayleySpectralGap n H S = sInf ((1 - ·) '' A) from congrArg sInf (Set.ext fun _ =>
  ⟨fun ⟨f, q, m, e⟩ => ⟨_, ⟨f, q, m, rfl⟩, (D f m).symm.trans e.symm⟩,
   fun ⟨_, ⟨f, q, m, rfl⟩, e⟩ => ⟨f, q, m, e.symm.trans (D f m).symm⟩⟩)]
 refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (le_csInf (ne.image _) L)
 obtain ⟨x, m, _⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup A) hε)
 linarith [csInf_le ⟨1 - sSup A, L⟩ ⟨x, m, rfl⟩]
private def c1_m3 {k} (a b d : Fin k) : Equiv.Perm (Fin k) := Equiv.swap a b * Equiv.swap b d
private lemma c1_ac {k} {a b d : Fin k} (h1 : a ≠ b) (h2 : b ≠ d) (h3 : a ≠ d) : c1_m3 a b d a = b
 ∧ c1_m3 a b d b = d ∧ c1_m3 a b d d = a ∧ ∀ x, x ≠ a → x ≠ b → x ≠ d → c1_m3 a b d x = x :=
 by
  open Equiv in exact ⟨by simp [c1_m3, swap_apply_of_ne_of_ne h1 h3],
  by simp [c1_m3, swap_apply_of_ne_of_ne h3.symm h2.symm], by simp [c1_m3],
  fun _ p q r => by simp [c1_m3, swap_apply_of_ne_of_ne q r, swap_apply_of_ne_of_ne p q]⟩
private lemma c1_c3 (k : ℕ) : Nat.card (threeCycleSet k) * 3 = k * (k - 1) * (k - 2) := by
 open Finset Equiv in
 classical
 have cy {a b d : Fin k} (p : a ≠ b) (q : b ≠ d) (r : a ≠ d) : c1_m3 a b d=c1_m3 b d a :=
  ext fun x => by
   obtain ⟨f1,f2,f3,f4⟩:=c1_ac p q r;obtain ⟨g1,g2,g3,g4⟩:=c1_ac q r.symm p.symm
   by_cases u : x=a; · simp_all
   by_cases v : x=b; · simp_all
   by_cases w : x=d <;> simp_all
 let mk {a b d : Fin k} (p : a ≠ b) (q : b ≠ d) (r : a ≠ d) : Fin 3 ↪ Fin k :=
  ⟨fun | 0 => a | 1 => b | 2 => d,fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩
 obtain ⟨n1,n2,n3⟩ : (0 : Fin 3) ≠ 1 ∧ (1 : Fin 3) ≠ 2 ∧ (0 : Fin 3) ≠ 2:=by omega
 let f (t : Fin 3 ↪ Fin k):=c1_m3 (t 0) (t 1) (t 2)
 have ct : (univ : Finset (Fin 3 ↪ Fin k)).card=k*(k - 1)*(k - 2):=by
  let g (t : Fin 3 ↪ Fin k):=(t 0,t 1,t 2)
  rw [← c1_ci (f:=g) _ fun s t h => DFunLike.ext _ _ fun i => by
    simp only [g,Prod.mk.injEq] at h;fin_cases i <;> simp_all,
   show univ.image g=univ.biUnion fun a => (univ.erase a).biUnion fun b =>
     ((univ.erase a).erase b).image fun d => (a,b,d) by
    ext ⟨a,b,d⟩;simp only [g,mem_image,mem_biUnion,mem_erase,mem_univ,true_and,and_true,
     Prod.mk.injEq];refine ⟨?_, ?_⟩
    · rintro ⟨t,rfl,rfl,rfl⟩
      exact ⟨_,_,t.2.ne n1.symm,_,⟨t.2.ne n2.symm,t.2.ne n3.symm⟩,rfl,rfl,rfl⟩
    · rintro ⟨_,_,p,_,⟨q,r⟩,rfl,rfl,rfl⟩;exact ⟨mk p.symm q.symm r.symm,rfl,rfl,rfl⟩,
   card_biUnion fun _ _ _ _ h => disjoint_left.mpr fun _ u v => by
    simp only [mem_biUnion,mem_image] at u v;rcases u with ⟨_,_,_,_,rfl⟩
    rcases v with ⟨_,_,_,_,e⟩;exact h (Prod.mk.inj e).1.symm,
   sum_const_nat (m:=(k - 1)*(k - 2)) fun a _ => by
    rw [card_biUnion fun _ _ _ _ h => disjoint_left.mpr fun _ u v => by
      rcases mem_image.mp u with ⟨_,_,rfl⟩;rcases mem_image.mp v with ⟨_,_,e⟩
      exact h (Prod.mk.inj (Prod.mk.inj e).2).1.symm,
     sum_const_nat (m:=k - 2) fun b hb => by
      rw [c1_ci _ fun _ _ h => by simpa using h,card_erase_of_mem hb,
       card_erase_of_mem (mem_univ a),card_fin];omega,
     card_erase_of_mem (mem_univ a),card_fin],card_fin,mul_assoc]
 rw [c1_nc,show (c1_S k).toFinset=univ.image f by
  ext c;simp only [c1_mt,mem_image,mem_univ,true_and]
  exact ⟨fun ⟨_,_,_,p,q,r,e⟩ => ⟨mk p q r,e.symm⟩,
   fun ⟨t,e⟩ => ⟨_,_,_,t.2.ne n1,t.2.ne n2,t.2.ne n3,e.symm⟩⟩, ← ct,
  card_eq_sum_card_image f univ]
 refine (sum_const_nat fun _ hc => ?_).symm;rcases mem_image.mp hc with ⟨t,_,rfl⟩
 have h1:=t.2.ne n1;have h2:=t.2.ne n2;have h3:=t.2.ne n3
 obtain ⟨f1,f2,f3,f4⟩:=c1_ac h1 h2 h3
 let r (i : Fin 3) : Fin 3 ↪ Fin k:=⟨fun j => t (i+j),fun _ _ h => add_left_cancel (t.2 h)⟩
 rw [show univ.filter (f · = f t)=univ.image r by
  refine Finset.ext fun s => ⟨fun hs => ?_,fun hs => ?_⟩
  · have e : f s=f t:=(c1_m1 hs).2
    obtain ⟨p1,p2,_,_⟩:=c1_ac (s.2.ne n1) (s.2.ne n2) (s.2.ne n3)
    replace p1:=(DFunLike.congr_fun e (s 0)).symm.trans p1
    replace p2:=(DFunLike.congr_fun e (s 1)).symm.trans p2
    obtain ⟨i,D⟩ : ∃ i,t i=s 0:=by
     by_contra q;exact s.2.ne n1 ((f4 _ (fun w => q ⟨0,w.symm⟩)
      (fun w => q ⟨1,w.symm⟩) (fun w => q ⟨2,w.symm⟩)).symm.trans p1)
    refine mem_image.mpr ⟨i,mem_univ _,DFunLike.ext _ _ fun j => ?_⟩
    have st {x y z} (p : t x=y) (q : f t y=z) (w : f t (t x)=t (x+1)) : t (x+1)=z :=
     w.symm.trans ((congrArg (f t) p).trans q)
    have q1:=st D p1 (by fin_cases i;exacts [f1,f2,f3]);have q2 : t (i+2)=s 2:=by
     rw [show (2 : Fin 3)=1+1 from rfl, ← add_assoc]
     exact st q1 p2 (by fin_cases i;exacts [f2,f3,f1])
    change t (i+j)=s j;fin_cases j;exacts [(congrArg t (add_zero i)).trans D,q1,q2]
  · rcases mem_image.mp hs with ⟨i,_,rfl⟩;refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have c1:=cy h1 h2 h3;have c2:=cy h2 h3.symm h1.symm
    fin_cases i;exacts [rfl,c1.symm,(c1.trans c2).symm],
  c1_ci _ fun _ _ h => by simpa using t.2 (DFunLike.congr_fun h 0),card_fin]
private lemma card_threeCycleSet (k : ℕ) : Nat.card (threeCycleSet k) = k * (k - 1) * (k - 2) / 3 :=
 by
 rw [← c1_c3, Nat.mul_div_cancel _ (by norm_num)]
private lemma threeCycle_mem_alt {k : ℕ} {c : Equiv.Perm (Fin k)} (hc : c ∈ threeCycleSet k) : c ∈
 alternatingGroup (Fin k) := by
 open Equiv.Perm in
 rcases hc with ⟨_,_,_,p,q,_,rfl⟩
 simp [mem_alternatingGroup,sign_swap p,sign_swap q]
private lemma card_alt_fin {k : ℕ} (hk : 2 ≤ k) : Fintype.card (alternatingGroup (Fin k)) =
 Nat.factorial k / 2 := by
 open Fintype in
 have h := @two_mul_card_alternatingGroup (Fin k) _ _
  (Fin.nontrivial_iff_two_le.mpr hk);rw [card_perm,card_fin] at h;omega
private lemma c1_f2 {m : ℕ} (hm : 2 ≤ m) : (m + 1).factorial / 2 = (m + 1) * (m.factorial / 2) :=
 by
 rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.dvd_factorial (by norm_num) hm)]
private lemma c1_tr {k} (F : Finset (c1_A k)) (s : Finset (Fin k)) (hs : s.card + 3 ≤ k) (i a b) (ha
 : a ∉ s) (hb : b ∉ s) (hF : ∀ σ : c1_A k, (∀ x ∈ s, σ.1 x = x) → ∀ g, σ * g ∈ F ↔ g ∈ F) :
 (F.filter (·.1 i = a)).card = (F.filter (·.1 i = b)).card := by
 open Finset in
 rcases eq_or_ne a b with rfl | h; · rfl
 have:=card_insert_le b (insert a s);have:=card_insert_le a s
 obtain ⟨u,_,q⟩:=exists_mem_notMem_of_card_lt_card (s:=insert b (insert a s)) (t:=univ)
  (by rw [card_fin];omega)
 simp only [mem_insert,not_or] at q;obtain ⟨g1,_,_,g4⟩:=c1_ac h (Ne.symm q.1) (Ne.symm q.2.1)
 let σ : c1_A k:=⟨_,threeCycle_mem_alt ⟨a,b,u,h,Ne.symm q.1,Ne.symm q.2.1,rfl⟩⟩
 have w:=hF σ fun x m => g4 x (fun e => ha (e ▸ m)) (fun e => hb (e ▸ m)) fun e => q.2.2 (e ▸ m)
 exact card_bij (fun g _ => σ * g) (fun g m => mem_filter.mpr ⟨(w g).mpr (c1_m1 m).1,
  (congrArg σ.1 (c1_m1 m).2).trans g1⟩) (fun _ _ _ _ => mul_left_cancel) fun g m =>
   ⟨σ⁻¹ * g,mem_filter.mpr ⟨(w _).mp (by simp [(c1_m1 m).1]),
    σ.1.symm_apply_eq.mpr ((c1_m1 m).2.trans g1.symm)⟩,by simp⟩
private lemma c1_x1 {k} (hk : 3 ≤ k) (i j : Fin k) : (Finset.univ.filter fun g : c1_A k => g.1 i =
 j).card = (k - 1).factorial / 2 := by
 open Finset in
 have t:=card_eq_sum_card_fiberwise (s:=univ) (f:=fun g : c1_A k => g.1 i)
  fun _ _ => mem_univ _
 rw [c1_sr fun b _ => c1_tr univ ∅ (by simpa using hk) i b j (notMem_empty _)
  (notMem_empty _) (by simp),sum_const,card_fin,smul_eq_mul,card_univ,
  card_alt_fin (by omega)] at t
 rcases k with _ | m; · omega
 rw [c1_f2 (by omega : 2 ≤ m)] at t;exact Nat.eq_of_mul_eq_mul_left (by omega) t.symm
private lemma c1_x2 {k} (hk : 4 ≤ k) {i₁ i₂ j₁ j₂ : Fin k} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
 (Finset.univ.filter fun g : c1_A k => g.1 i₁ = j₁ ∧ g.1 i₂ = j₂).card = (k - 2).factorial / 2 := by
 open Finset in
 let F:=univ.filter fun g : c1_A k => g.1 i₁ = j₁
 have t:=card_eq_sum_card_fiberwise (s:=F) (t:=univ.erase j₁) (f:=(·.1 i₂)) fun g h =>
  mem_erase.mpr ⟨fun e => hi (g.1.injective ((c1_m1 h).2.trans e.symm)),mem_univ _⟩
 rw [c1_sr fun b hb => c1_tr F {j₁} (by simpa using hk) i₂ b j₂
  (notMem_singleton.mpr (mem_erase.mp hb).1) (notMem_singleton.mpr hj.symm) fun σ q g => by
   have e:=q j₁ (mem_singleton_self _);simp only [F,mem_filter,mem_univ,true_and]
   exact ⟨fun w => σ.1.injective (w.trans e.symm),fun w => (congrArg σ.1 w).trans e⟩,sum_const,
  card_erase_of_mem (mem_univ j₁),card_fin,smul_eq_mul,c1_x1 (by omega)] at t
 simp only [F,filter_filter] at t;obtain ⟨m,rfl⟩ : ∃ m,k=m+3:=⟨k - 3,by omega⟩
 change (m+2).factorial / 2=(m+2)*_ at t;rw [c1_f2 (m:=m+1) (by omega)] at t
 exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m+2) t.symm
private noncomputable def c1_cf (k : ℕ) : Finset (c1_A k) :=
 @Finset.filter _ (·.1 ∈ c1_S k) (Classical.decPred _) Finset.univ
private lemma c1_mc {k} {c : c1_A k} : c ∈ c1_cf k ↔ c.1 ∈ threeCycleSet k :=
 (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_iff_right (Finset.mem_univ c))
private lemma c1_cs {k} (φ : c1_A k → ℝ) : (∑ᶠ c : threeCycleSet k, φ ⟨c.1, threeCycle_mem_alt c.2⟩)
 = ∑ c ∈ c1_cf k, φ c := by
 classical
 rw [c1_ff];exact Finset.sum_bij (fun c _ => ⟨c.1,_⟩)
  (fun c _ => c1_mc.mpr c.2)
  (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : c1_A k → _) h))
  (fun c h => ⟨⟨c.1,c1_mc.mp h⟩,Finset.mem_univ _,rfl⟩) fun _ _ => rfl
private lemma c1_cc (k) : (c1_cf k).card = Nat.card (threeCycleSet k) := by
 classical
 simpa [c1_ff, ← Nat.card_eq_fintype_card] using (c1_cs (k:=k) fun _ => 1).symm
private def c1_em {m} (i : Fin (m + 1)) (u : c1_A m) : c1_A (m + 1) :=
 open Equiv.Perm in let e : Fin m ↪ _ := ⟨i.succAbove, Fin.succAbove_right_injective⟩
 ⟨u.1.viaFintypeEmbedding e, mem_alternatingGroup.mpr <|
  (u.1.viaFintypeEmbedding_sign e).trans (mem_alternatingGroup.mp u.2)⟩
private lemma c1_eo {m} (i : Fin (m + 1)) : (∀ a b, c1_em i (a * b) = c1_em i a * c1_em i b) ∧ (∀ u,
 (c1_em i u).1 i = i) ∧ Function.Injective (c1_em i) ∧ (c1_cf m).image (c1_em i) = (c1_cf (m +
 1)).filter (·.1 i = i) := by
 open Finset Equiv Equiv.Perm in
 let e : Fin m ↪ Fin (m+1):=⟨i.succAbove,Fin.succAbove_right_injective⟩
 let V (a : Perm (Fin m)):=a.viaFintypeEmbedding e
 have mv (a b) : V (a*b)=V a*V b:=Perm.ext fun x => by
  rcases em (x ∈ Set.range e) with ⟨_,rfl⟩ | h <;>
   simp [V,viaFintypeEmbedding_apply_image,viaFintypeEmbedding_apply_notMem_range, *]
 have fx (u) : (c1_em i u).1 i=i :=
  viaFintypeEmbedding_apply_notMem_range u.1 e fun ⟨x,h⟩ => i.succAbove_ne x h
 have sw (a b) : V (swap a b)=swap (e a) (e b):=Perm.ext fun x => by
  rcases em (x ∈ Set.range e) with ⟨_,rfl⟩ | h
  · simp only [V,viaFintypeEmbedding_apply_image,swap_apply_def,
     EmbeddingLike.apply_eq_iff_eq];split_ifs <;> rfl
  · rw [viaFintypeEmbedding_apply_notMem_range _ e h,
     swap_apply_of_ne_of_ne (fun q => h ⟨a,q.symm⟩) fun q => h ⟨b,q.symm⟩]
 refine ⟨fun a b => Subtype.ext (mv a.1 b.1),fx,fun a b h => Subtype.ext <| Perm.ext fun x =>
  e.2 <| by
   have q : V a.1 (e x)=V b.1 (e x):=Perm.congr_fun (congrArg Subtype.val h) (e x)
   rwa [viaFintypeEmbedding_apply_image,viaFintypeEmbedding_apply_image] at q,
  Finset.ext fun c => ?_⟩
 simp only [mem_image,mem_filter,c1_mc];refine ⟨?_, ?_⟩
 · rintro ⟨u,⟨a,b,d,p,q,r,hu⟩,rfl⟩
   exact ⟨⟨e a,e b,e d,e.2.ne p,e.2.ne q,e.2.ne r,
    by change V u.1=_;rw [hu,mv,sw,sw]⟩,fx u⟩
 · rintro ⟨⟨a,b,d,p,q,r,hc⟩,D⟩
   obtain ⟨g1,g2,g3,_⟩:=c1_ac p q r;change c.1=c1_m3 a b d at hc;rw [hc] at D
   have ne {x y} (h : c1_m3 a b d x=y) (w : x ≠ y) : x ≠ i:=fun k =>
    w (k.trans (D.symm.trans ((congrArg (c1_m3 a b d) k.symm).trans h)))
   obtain ⟨x,rfl⟩:=Fin.exists_succAbove_eq (ne g1 p)
   obtain ⟨y,rfl⟩:=Fin.exists_succAbove_eq (ne g2 q)
   obtain ⟨z,rfl⟩:=Fin.exists_succAbove_eq (ne g3 r.symm);have E : c1_m3 x y z ∈ c1_S m :=
    ⟨x,y,z,e.2.ne_iff.mp p,e.2.ne_iff.mp q,e.2.ne_iff.mp r,rfl⟩
   exact ⟨⟨_,threeCycle_mem_alt E⟩,E,Subtype.ext <| by
    change V (swap _ _*swap _ _)=c.1;rw [mv,sw,sw,hc];rfl⟩
private lemma c1_ai : ∀ k, 3 ≤ k → ∀ f : c1_A k → ℝ, (∑ g, f g = 0) → 2 * (k : ℝ) * (k - 2) * (∑ g,
 f g ^ 2) ≤ ∑ c ∈ c1_cf k, ∑ g, (f g - f (g * c)) ^ 2 := by
 open Finset Equiv in
 intro k hk;induction k,hk using Nat.le_induction with
 | base =>
  intro f O
  have e3 : c1_cf 3=univ.erase 1:=eq_of_subset_of_card_le (fun c h => mem_erase.mpr ⟨fun e => by
    rcases c1_mc.mp h with ⟨a,b,d,p,q,r,hc⟩
    exact p ((Perm.congr_fun (congrArg Subtype.val e) a).symm.trans
     ((Perm.congr_fun hc a).trans (c1_ac p q r).1)),mem_univ _⟩) (by
     rw [c1_cc,card_threeCycleSet,card_erase_of_mem (mem_univ _),card_univ,
      card_alt_fin (by omega)];norm_num)
  have t : (∑ c : c1_A 3, ∑ g,(f g - f (g*c)) ^ 2)=6 * ∑ g,f g ^ 2:=by
   have sr (c) : ∑ g,f (g*c) ^ 2 = ∑ g,f g ^ 2:=Fintype.sum_equiv (Equiv.mulRight c) _ _
    fun _ => rfl
   have sl (g) : ∑ c,f (g*c)=0 :=
    (Fintype.sum_equiv (Equiv.mulLeft g) _ f fun _ => rfl).trans O
   simp_rw [sub_sq,c1_sa,c1_ss,sr,mul_assoc, ← mul_sum,c1_sc,card_univ,
    card_alt_fin (k:=3) (by omega),show Nat.factorial 3 / 2=3 from rfl]
   rw [sum_comm];simp_rw [← mul_sum,sl,mul_zero,sum_const_zero];push_cast;ring1
  rw [← add_sum_erase _ _ (mem_univ 1), ← e3] at t;simp only [mul_one,sub_self,
   zero_pow two_ne_zero,sum_const_zero,zero_add] at t
  norm_num;linarith
 | succ m hm ih =>
  intro f O;set N:=((m.factorial / 2 : ℕ) : ℝ);set M:=(((m - 1).factorial / 2 : ℕ) : ℝ)
  have Y : 0 < N:=c1_cp (Nat.div_pos (Nat.factorial_le (by omega : 2 ≤ m))
   zero_lt_two)
  have cm : (Fintype.card (c1_A m) : ℝ)=N:=by rw [card_alt_fin (by omega)]
  let φ (i j : Fin (m+1)):=N⁻¹ * ∑ h : c1_A (m+1) with h.1 i=j,f h
  set V := ∑ g,f g ^ 2;set T:=N * ∑ i, ∑ j, φ i j ^ 2;set K : ℝ := (m : ℝ)+1
  have hc (i) : ∑ g,f g * φ i (g.1 i)=N * ∑ j, φ i j ^ 2:=by
   rw [← sum_fiberwise_of_maps_to (g:=(·.1 i)) (fun _ _ => mem_univ _),mul_sum]
   exact c1_sr fun j _ => by
    rw [c1_sr (g:=(f · * φ i j)) fun _ h => by rw [(c1_m1 h).2], ← sum_mul]
    dsimp only [φ];have:=Y.ne'; field_simp
  have hd (i) : ∑ g : c1_A (m+1), φ i (g.1 i) ^ 2=N * ∑ j, φ i j ^ 2:=by
   rw [← sum_fiberwise_of_maps_to (g:=(·.1 i)) (fun _ _ => mem_univ _),mul_sum]
   exact c1_sr fun j _ => by
    rw [c1_sr (g:=fun _ => φ i j ^ 2) fun _ h => by rw [(c1_m1 h).2],c1_sc,
     c1_x1 (by omega)];rfl
  have hS : m*T ≤ K*V:=by
   have hM : N=m*M:=by
    rcases m with _ | r; · omega
    simpa [N,M] using congrArg (Nat.cast (R := ℝ)) (c1_f2 (m:=r) (by omega))
   let Q (g : c1_A (m+1)) := ∑ i, φ i (g.1 i);have hQ : m * ∑ g,Q g ^ 2 ≤ K*T:=by
    set Z:=(N+M) * ∑ i, ∑ j, φ i j ^ 2
    have : ∑ g,Q g ^ 2 ≤ Z:=by
     simp_rw [Q,sq,sum_mul,mul_sum]
     rw [sum_comm,c1_sr fun a _ => sum_comm.trans (show (∑ b, ∑ g : c1_A (m+1),
       φ a (g.1 a) * φ b (g.1 b))=(N+M)*(∑ j, φ a j ^ 2) - M * ∑ b, ∑ j, φ a j * φ b j by
      have ho (b) (hb : b ∈ univ.erase a) :
        ∑ g : c1_A (m+1), φ a (g.1 a) * φ b (g.1 b) = -M * ∑ j, φ a j * φ b j:=by
       have e:=(mem_erase.mp hb).1.symm;have s0 : ∑ x, φ b x=0:=by
        simp_rw [φ, ← mul_sum,sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) f,O,mul_zero]
       have fj (j) : ∑ g : c1_A (m+1) with g.1 a=j, φ a (g.1 a) * φ b (g.1 b) =
         -M*(φ a j * φ b j):=by
        rw [← sum_fiberwise_of_maps_to (t:=univ.erase j) (g:=(·.1 b)) fun g h =>
         mem_erase.mpr ⟨fun q => e (g.1.injective ((c1_m1 h).2.trans q.symm)),mem_univ _⟩,
         c1_sr (g:=fun l => M*(φ a j * φ b l)) fun l hl => by
          rw [filter_filter,c1_sr (g:=fun _ => φ a j * φ b l) fun _ h => by
           rcases (c1_m1 h).2 with ⟨p,q⟩;rw [p,q],c1_sc,
           c1_x2 (by omega) e (mem_erase.mp hl).1.symm];rfl,
         ← mul_sum, ← mul_sum,sum_erase_eq_sub (mem_univ j),s0];ring1
       rw [← sum_fiberwise_of_maps_to (g:=(·.1 a)) (fun _ _ => mem_univ _)]
       simp_rw [fj, ← mul_sum]
      rw [← add_sum_erase _ _ (mem_univ a),c1_sr ho]
      conv_rhs => rw [← add_sum_erase _ (fun b => ∑ j, φ a j * φ b j) (mem_univ a)]
      simp_rw [← sq,hd a,neg_mul,sum_neg_distrib, ← mul_sum];ring1),c1_ss, ← mul_sum,
      ← mul_sum]
     refine sub_le_self _ (mul_nonneg (Nat.cast_nonneg _ : 0 ≤ M)
      ((c1_sn univ fun j => ∑ i, φ i j).trans_eq ?_))
     simp_rw [sq,sum_mul,mul_sum];rw [sum_comm];exact c1_sr fun _ _ => sum_comm
    exact (c1_ml this m.cast_nonneg).trans_eq (by simp only [Z,T,K,hM];ring1)
   have hq:=c1_sn univ fun g => K*f g - m*Q g
   simp_rw [sub_sq,mul_pow,show ∀ g,2*(K*f g)*(m*Q g)=2*K*m*(f g*Q g) by
    intro;ring1,c1_sa,c1_ss, ← mul_sum,show ∑ g,f g*Q g=T by
     simp_rw [Q,mul_sum];rw [sum_comm,show T=N*_ by rfl,mul_sum]
     exact c1_sr fun i _ => hc i] at hq
   exact le_of_mul_le_mul_left (by nlinarith [c1_ml hQ m.cast_nonneg])
    (by positivity : 0 < K)
  have ha:=sum_le_sum (s:=univ) fun (i : Fin (m+1)) _ => show 2*(m : ℝ)*(m - 2) *
    (V - N * ∑ j, φ i j ^ 2) ≤ ∑ c ∈ (c1_cf (m+1)).filter (·.1 i=i), ∑ g,
    (f g - f (g*c)) ^ 2 by
   let E:=c1_em i;obtain ⟨ml,fx,J,cy⟩:=c1_eo i
   have sh (ψ : _ → _ → ℝ) (h : ∀ u g, ψ g (g*E u) = ψ (g*E u) (g*E u)) :
     ∑ g, ∑ u, ψ g (g*E u)=N * ∑ g, ψ g g:=by
    rw [sum_comm,c1_sr (g:=fun _ => ∑ g, ψ g g) fun u _ =>
     Fintype.sum_equiv (Equiv.mulRight (E u)) _ _ (h u),c1_sc,card_univ,cm]
   have hs:=sum_le_sum (s:=univ) fun (g : c1_A (m+1)) _ => show 2*(m : ℝ)*(m - 2) *
     (∑ u,(f (g*E u) - φ i (g.1 i)) ^ 2) ≤ ∑ c ∈ c1_cf m, ∑ u,
     (f (g*E u) - f (g*E u*E c)) ^ 2 by
    have D : Function.Injective (g*E ·):=fun _ _ h => J (mul_left_cancel h)
    refine (ih (fun u => f (g*E u) - φ i (g.1 i)) ?_).trans_eq
     (by simp only [E,ml, ← mul_assoc,sub_sub_sub_cancel_right])
    rw [c1_ss, ← sum_image D.injOn,show univ.image (g*E ·) =
      univ.filter (·.1 i=g.1 i) by
     refine eq_of_subset_of_card_le (fun _ h => ?_) (by
      rw [c1_x1 (by omega),c1_ci _ D,card_univ,card_alt_fin (by omega)];exact le_rfl)
     rcases mem_image.mp h with ⟨u,_,rfl⟩
     exact mem_filter.mpr ⟨mem_univ _,show g.1 ((E u).1 i)=g.1 i by rw [fx]⟩,
     c1_sc,card_univ,cm];dsimp only [φ]
    rw [mul_inv_cancel_left₀ Y.ne', sub_self]
   rw [← mul_sum,sh (fun g h => (f h - φ i (g.1 i)) ^ 2) fun u g => congrArg
     (fun x => (f (g*E u) - φ i x) ^ 2) (congrArg g.1 (fx u)).symm,
    show ∑ g,(f g - φ i (g.1 i)) ^ 2=V - N * ∑ j, φ i j ^ 2 by
     simp_rw [sub_sq,c1_sa,c1_ss,mul_assoc, ← mul_sum,hc i,hd i,V];ring1,sum_comm,
    c1_sr (g:=fun c => N * ∑ g,(f g - f (g*E c)) ^ 2) fun c _ =>
     sh (fun _ h => (f h - f (h*E c)) ^ 2) fun _ _ => rfl, ← mul_sum] at hs
   rw [← cy,sum_image J.injOn];exact le_of_mul_le_mul_left (by linarith) Y
  rw [← mul_sum,c1_ss,c1_sc,card_fin, ← mul_sum] at ha;simp_rw [sum_filter] at ha
  conv at ha => rhs;rw [sum_comm,c1_sr (g:=fun c => ((m : ℝ) - 2) * ∑ g,(f g - f (g*c)) ^ 2)
    fun c hc => by
     simp only [sum_ite,sum_const_zero,add_zero,c1_sc];congr 1
     rcases c1_mc.mp hc with ⟨a,b,d,p,q,r,he⟩;obtain ⟨g1,g2,g3,g4⟩:=c1_ac p q r
     rw [show univ.filter (fun x => c.1 x=x)=((univ.erase a).erase b).erase d by
       ext x;simp only [he,mem_filter,mem_univ,true_and,mem_erase]
       exact ⟨fun h => ⟨fun e => r (g3.symm.trans (e ▸ h)),fun e => q ((e ▸ h).symm.trans g2),
        fun e => p ((e ▸ h).symm.trans g1),trivial⟩,fun ⟨u,v,w,_⟩ => g4 x w v u⟩,
      card_erase_of_mem (by simp [r.symm,q.symm]),card_erase_of_mem (by simp [p.symm]),
      card_erase_of_mem (mem_univ a),card_fin,show m+1 - 1 - 1 - 1=m - 2 by omega,
      Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat], ← mul_sum]
  have : (3 : ℝ) ≤ m:=mod_cast hm;push_cast at ha ⊢; dsimp only [K] at hS
  have h1 : 2*(m : ℝ)*((m+1)*V - T) ≤ _ :=
   le_of_mul_le_mul_left (a:=(m : ℝ) - 2) (by dsimp only [T];linarith) (by linarith)
  linarith [show 2*((m : ℝ)+1)*(m+1 - 2)*V =
   2*m*((m+1)*V - T) - 2*((m+1)*V - m*T) by ring1]
private lemma alt_threeCycle_dirichlet_ge : ∀ (k : ℕ), 3 ≤ k → ∀ f : alternatingGroup (Fin k) → ℝ,
 (∑ g : alternatingGroup (Fin k), f g = 0) → ((3 : ℝ) / ((k : ℝ) - 1)) * (∑ g : alternatingGroup
 (Fin k), f g ^ 2) ≤ ((2 : ℝ) * (Nat.card (threeCycleSet k) : ℝ))⁻¹ * ∑ᶠ c : threeCycleSet k, ∑ g :
 alternatingGroup (Fin k), (f g - f ⟨g.1 * c.1, (alternatingGroup (Fin k)).mul_mem g.2
 (threeCycle_mem_alt c.2)⟩) ^ 2 := fun k hk f hf0 => by
 have hc : (Nat.card (c1_S k) : ℝ) * 3 = (k : ℝ) * (k - 1) * (k - 2) := by
  simpa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)] using
   congrArg (Nat.cast (R := ℝ)) (c1_c3 k)
 have : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk; have p : (0 : ℝ) < Nat.card (c1_S k) := by
  nlinarith [mul_pos (by linarith : (0 : ℝ) < k - 1) (by linarith : (0 : ℝ) < k - 2)]
 rw [c1_cs fun c => ∑ g, (f g - f ⟨g.1 * c.1, (c1_A k).mul_mem g.2 c.2⟩) ^ 2,
  le_inv_mul_iff₀ (by positivity)]
 refine (le_of_eq ?_).trans (c1_ai k hk f hf0); have : (k : ℝ) - 1 ≠ 0 := by linarith
 field_simp; nlinarith [congrArg (· * ∑ g, f g ^ 2) hc]
/-- Exact spectral gap `3 / (k - 1)` of the uniform random 3-cycle walk on `A_k` for all `k >= 3`,
with equality attained by centered point-indicator test functions. -/
theorem alternating_three_cycle_spectral_gap (k : ℕ) (hk : 3 ≤ k) :
    (∀ f : Equiv.Perm (Fin k) → ℝ,
      (∑ᶠ g : alternatingGroup (Fin k), f g.1 = 0) →
      ((3 : ℝ) / ((k : ℝ) - 1)) * (∑ᶠ g : alternatingGroup (Fin k), f g.1 ^ 2) ≤
        ((2 : ℝ) * (Nat.card (threeCycleSet k) : ℝ))⁻¹ *
          ∑ᶠ c : threeCycleSet k, ∑ᶠ g : alternatingGroup (Fin k), (f g.1 - f (g.1 * c.1)) ^ 2) ∧
    (∃ f : Equiv.Perm (Fin k) → ℝ,
      (∑ᶠ g : alternatingGroup (Fin k), f g.1 = 0) ∧
      (∃ g : alternatingGroup (Fin k), f g.1 ≠ 0) ∧
      ((2 : ℝ) * (Nat.card (threeCycleSet k) : ℝ))⁻¹ *
        (∑ᶠ c : threeCycleSet k, ∑ᶠ g : alternatingGroup (Fin k), (f g.1 - f (g.1 * c.1)) ^ 2) =
        ((3 : ℝ) / ((k : ℝ) - 1)) * (∑ᶠ g : alternatingGroup (Fin k), f g.1 ^ 2)) := by
 open Finset Equiv in
 classical
 refine ⟨fun f h => ?_, ?_⟩
 · rw [c1_ff] at h ⊢
   simpa only [c1_ff] using alt_threeCycle_dirichlet_ge k hk (f ·.1) h
 · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
   set K := ((m + 1 : ℕ) : ℝ); set q := ((m.factorial / 2 : ℕ) : ℝ)
   have hK : K = m + 1 := by simp [K]
   have E : (2 : ℝ) ≤ m := mod_cast (by omega : 2 ≤ m)
   let u (i) (g : Perm (Fin (m + 1))) : ℝ := if g i = 0 then 1 else 0
   have D (i) : ∑ g : c1_A (m + 1), u i g.1 = q := by simp [u, c1_x1 hk i 0, q]
   have cd : (Fintype.card (c1_A (m + 1)) : ℝ) = K * q := by
    rw [card_alt_fin (by omega), c1_f2 (by omega), Nat.cast_mul]
   let f (g) := K * u 0 g - 1; refine ⟨f, by simp only [c1_ff, f, c1_ss, ← mul_sum, D, c1_sc,
     card_univ, mul_one, cd, sub_self],
    ⟨1, by simp only [f, u, Subgroup.coe_one, Perm.one_apply, ↓reduceIte]; linarith⟩, ?_⟩
   simp_rw [c1_ff (α := c1_A (m + 1))]
   have mv : ((c1_cf (m + 1)).filter (¬·.1 0 = 0)).card = m * (m - 1) := by
    have a := card_filter_add_card_filter_not (s := c1_cf (m + 1)) (·.1 0 = 0)
    obtain ⟨_, _, J, cy⟩ := c1_eo (0 : Fin (m + 1)); rw [← cy, c1_ci _ J, c1_cc, c1_cc] at a
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    have h := congrArg (· * 3) a; rw [add_mul, c1_c3, c1_c3] at h
    change (r + 2) * (r + 1) * r + _ * 3 = (r + 3) * (r + 2) * (r + 1) at h
    change _ = (r + 2) * (r + 1)
    linarith [show (r + 2) * (r + 1) * r + (r + 2) * (r + 1) * 3 = (r + 3) * (r + 2) * (r + 1) by
     ring1]
   set C := (Nat.card (c1_S (m + 1)) : ℝ); have hc : C * 3 = K * m * (m - 1) := by
    simpa [C, K, Nat.cast_sub (by omega : 1 ≤ m)] using congrArg (Nat.cast (R := ℝ))
     (c1_c3 (m + 1))
   have : 0 < C := by nlinarith [mul_pos (by linarith : 0 < K) (by linarith : (0 : ℝ) < m - 1)]
   rw [show ∑ g : c1_A (m + 1), f g.1 ^ 2 = K * m * q by
     simp_rw [show ∀ g, f g ^ 2 = (K ^ 2 - 2 * K) * u 0 g + 1 by
      intro; dsimp only [f, u]; split_ifs <;> ring1, c1_sa, ← mul_sum, D, c1_sc,
      card_univ, cd, mul_one, hK]; ring1,
    c1_cs fun c => ∑ g : c1_A (m + 1), (f g.1 - f (g.1 * c.1)) ^ 2,
    c1_sr (g := fun c => if ¬c.1 0 = 0 then 2 * K ^ 2 * q else 0) fun c _ => by
     by_cases h0 : c.1 0 = 0; · simp [f, u, h0]
     rw [if_pos h0]; simp_rw [show ∀ g : c1_A (m + 1), (f g.1 - f (g.1 * c.1)) ^ 2 =
       K ^ 2 * (u 0 g.1 + u (c.1 0) g.1) by
      intro g; by_cases e : g.1 0 = 0 <;> by_cases w : g.1 (c.1 0) = 0 <;>
       simp only [f, u, Perm.mul_apply, e, w, ↓reduceIte]
      exacts [(h0 (g.1.injective (w.trans e.symm))).elim, by ring1, by ring1, by ring1],
      ← mul_sum, c1_sa, D]; ring1, ← sum_filter, c1_sc, mv, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ m), show K - 1 = m by linarith,
    show 3 / (m : ℝ) * (K * m * q) = 3 * K * q by
     have : (m : ℝ) ≠ 0 := by linarith
     field_simp,
    inv_mul_eq_iff_eq_mul₀ (by positivity), show 2 * C * (3 * K * q) = 2 * K * q * (C * 3) by
     ring1, hc]; ring1
private def flipCoord {d : ℕ} (r : Fin d) (v : Fin d → Bool) : Fin d → Bool := fun i => if i = r
 then !v i else v i
private def flipSub (q : ℕ) : Finset (Fin q → Bool) := Finset.univ.filter fun b => Even
 (Finset.univ.filter fun i : Fin q => b i = true).card
private def flipStep {q : ℕ} (i j : Fin q) (b : Fin q → Bool) : Fin q → Bool := fun x => if x = i
 then !b x else if x = j then !b x else b x
private def twistSub (q : ℕ) : Finset (Fin q → ZMod 3) := Finset.univ.filter fun w => ∑ i : Fin q, w
 i = 0
private def twistStep {q : ℕ} (i j : Fin q) (w : Fin q → ZMod 3) : Fin q → ZMod 3 := fun x => if x =
 i then w x + 1 else if x = j then w x - 1 else w x
private lemma hypercube_dirichlet_ge : ∀ (d : ℕ) (f : (Fin d → Bool) → ℝ), (∑ v : Fin d → Bool, f v
 = 0) → (4 : ℝ) * (∑ v : Fin d → Bool, f v ^ 2) ≤ ∑ r : Fin d, ∑ v : Fin d → Bool, (f v - f
 (flipCoord r v)) ^ 2 := by
 open Finset in
 intro d;induction d with
 | zero => intro f h;rw [univ_unique,sum_singleton] at h ⊢; simp [h]
 | succ d ih =>
  intro f O;let C := @Fin.cons d fun _ => Bool
  have hs (φ : _ → ℝ) : ∑ v, φ v=(∑ u, φ (C false u)) + ∑ u, φ (C true u):=by
   let e : Bool × _ ≃ _:=⟨fun p => C p.1 p.2,fun v => (v 0,Fin.tail v),
    fun _ => Prod.ext rfl (funext fun _ => rfl),Fin.cons_self_tail⟩
   rw [← Fintype.sum_equiv e (φ <| e ·) φ fun _ => rfl,Fintype.sum_prod_type,Fintype.sum_bool,
    add_comm];rfl
  let g (u):=2⁻¹ * (f (C false u)+f (C true u))
  have c0 (b u) : flipCoord 0 (C b u)=C (!b) u:=funext <| Fin.cases rfl fun _ => rfl
  have cs (r : Fin d) (b u) : flipCoord r.succ (C b u)=C b (flipCoord r u) :=
   funext <| Fin.cases (if_neg r.succ_ne_zero.symm) fun _ => by simp [C,flipCoord,Fin.succ_inj]
  have h0 : (∑ v,(f v - f (flipCoord 0 v)) ^ 2)+8*(∑ u,g u ^ 2)=4 * ∑ v,f v ^ 2:=by
   simp_rw [hs,mul_add,mul_sum, ← c1_sa,c0,g,Bool.not_false,Bool.not_true]
   exact c1_sr fun _ _ => by ring1
  have D : 2*(∑ r, ∑ u,(g u - g (flipCoord r u)) ^ 2) ≤
    ∑ r : Fin d, ∑ v,(f v - f (flipCoord r.succ v)) ^ 2:=by
   rw [mul_sum];refine sum_le_sum fun r _ => ?_
   rw [hs,mul_sum, ← c1_sa];refine sum_le_sum fun u _ => ?_
   rw [cs,cs];dsimp only [g];nlinarith [sq_nonneg ((f (C false u) - f (C false (flipCoord r u)))
    - (f (C true u) - f (C true (flipCoord r u))))]
  rw [Fin.sum_univ_succ];linarith [ih g (by simp [g, ← mul_sum,c1_sa, ← hs f,O])]
private lemma c1_wt {m} (j : Fin (m + 1)) (v : _ → Bool) : (Finset.univ.filter (v · = true)).card =
 (if v j = true then 1 else 0) + (Finset.univ.filter fun r => v (j.succAbove r) = true).card := by
 simp_rw [Finset.card_filter];exact Fin.sum_univ_succAbove _ j
private lemma c1_ef {q} (i : Fin q) (b) : Even (Finset.univ.filter (flipCoord i b · = true)).card ↔
 ¬Even (Finset.univ.filter (b · = true)).card := by
 obtain ⟨m,rfl⟩ : ∃ m,q=m+1:=⟨q - 1,by have:=i.2;omega⟩
 rw [c1_wt i,c1_wt i b];simp only [flipCoord, ↓reduceIte,Fin.succAbove_ne]
 cases b i <;> simp [Nat.even_add_one,add_comm 1]
private lemma flipStep_mem {q : ℕ} {i j : Fin q} (hij : i ≠ j) {b : Fin q → Bool} (hb : b ∈ flipSub
 q) : flipStep i j b ∈ flipSub q := by
 rw [show flipStep i j b=flipCoord j (flipCoord i b) by
  ext x;simp only [flipStep,flipCoord];split_ifs <;> simp_all]
 simpa only [flipSub,Finset.mem_filter,Finset.mem_univ,true_and,c1_ef,not_not] using hb
private def c1_fi {m} (j : Fin (m + 1)) (u : Fin m → Bool) : Fin (m + 1) → Bool :=
 j.insertNth ((Finset.univ.filter (u · = true)).card % 2 == 1) u
private lemma c1_fb {m} (j : Fin (m + 1)) : Finset.univ.image (c1_fi j) = flipSub (m + 1) ∧
 Function.Injective (c1_fi j) := by
 open Finset in
 refine ⟨Subset.antisymm (fun _ h => ?_) (fun b hb => ?_),fun _ _ h => funext fun r => by
  simpa [c1_fi] using congrFun h (j.succAbove r)⟩
 · rcases mem_image.mp h with ⟨u,_,rfl⟩
   simp only [flipSub,c1_fi,mem_filter,mem_univ,true_and,Nat.even_iff,c1_wt j,
    Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,beq_iff_eq];split_ifs <;> omega
 · refine mem_image.mpr ⟨(b <| j.succAbove ·),mem_univ _,funext <| Fin.succAboveCases j ?_
    (j.insertNth_apply_succAbove _ _)⟩
   have e:=(c1_m1 hb).2;rw [Nat.even_iff,c1_wt j] at e;rw [c1_fi,Fin.insertNth_apply_same]
   cases h : b j <;> simp only [h, ↓reduceIte,Bool.false_eq_true,beq_iff_eq,
    beq_eq_false_iff_ne] at e ⊢ <;> omega
private lemma flipSub_card {q : ℕ} (hq : 1 ≤ q) : (flipSub q).card = 2 ^ (q - 1) := by
 obtain ⟨m,rfl⟩ : ∃ m,q=m+1:=⟨q - 1,by omega⟩;obtain ⟨e,i⟩:=c1_fb (0 : Fin (m+1))
 rw [← e,c1_ci _ i];simp
private lemma zmod2_twoFlip_gap_gen {q : ℕ} (hq : 2 ≤ q) (f : (Fin q → Bool) → ℝ) (hf0 : ∑ b ∈
 flipSub q, f b = 0) : ((2 : ℝ) / (q : ℝ)) * (∑ b ∈ flipSub q, f b ^ 2) ≤ ((2 : ℝ) * ((q : ℝ) * ((q
 : ℝ) - 1)))⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 ≠ p.2), ∑ b ∈
 flipSub q, (f b - f (flipStep p.1 p.2 b)) ^ 2 := by
 open Finset in
 obtain ⟨m,rfl⟩ : ∃ m,q=m+1:=⟨q - 1,by omega⟩
 set S:=flipSub (m+1);set E := ∑ b ∈ S,f b ^ 2
 have sb (j : Fin (m+1)) (φ : _ → ℝ) : ∑ u, φ (c1_fi j u) = ∑ b ∈ S, φ b:=by
  obtain ⟨e,i⟩:=c1_fb j;dsimp only [S];rw [← e,sum_image i.injOn]
 have st (j : Fin (m+1)) (r : Fin m) (u) :
   c1_fi j (flipCoord r u)=flipStep (j.succAbove r) j (c1_fi j u) :=
  funext <| Fin.succAboveCases j (by
   have e:=c1_ef r u;simp only [Nat.even_iff] at e
   simp only [c1_fi,flipStep,Fin.insertNth_apply_same,(j.succAbove_ne r).symm, ↓reduceIte]
   cases h : ((univ.filter (u · = true)).card % 2 == 1) <;>
    simp only [beq_iff_eq,beq_eq_false_iff_ne,Bool.not_true,Bool.not_false] at h ⊢ <;> omega)
   fun s => by
    simp only [c1_fi,flipCoord,flipStep,Fin.insertNth_apply_succAbove,
    Fin.succAbove_right_injective.eq_iff,j.succAbove_ne s, ↓reduceIte]
 let D (i j) := ∑ b ∈ S,(f b - f (flipStep i j b)) ^ 2
 have hs:=sum_le_sum (s:=univ) fun (j : Fin (m+1)) _ => show 4*E ≤
   ∑ r,D (j.succAbove r) j by
  have h:=hypercube_dirichlet_ge m (f <| c1_fi j ·) (by rwa [sb]);simp_rw [st] at h
  rwa [sb j (f · ^ 2),c1_sr fun r _ => sb j fun b => (f b - f (flipStep _ j b)) ^ 2] at h
 rw [c1_sc,card_fin,show (∑ j, ∑ r,D (j.succAbove r) j) =
   ∑ p ∈ univ.filter (fun p : Fin (m+1) × _ => p.1 ≠ p.2),D p.1 p.2 by
  rw [sum_filter,Fintype.sum_prod_type_right];exact c1_sr fun j _ => by
   rw [Fin.sum_univ_succAbove _ j];simp [j.succAbove_ne]] at hs
 have hm : (0 : ℝ) < m:=c1_cp (by omega);push_cast at hs ⊢
 rw [add_sub_cancel_right,le_inv_mul_iff₀ (by positivity),
  show 2*(((m : ℝ)+1)*m)*(2 / (m+1)*E)=4*m*E by
   have : (m : ℝ)+1 ≠ 0:=by linarith
   field_simp;ring1]
 nlinarith [c1_sn S f]
private lemma zmod3_cases (t : ZMod 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
 fin_cases t;exacts [Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)]
private lemma twistSub_card (q : ℕ) : (twistSub (q + 1)).card = 3 ^ q := by
 open Finset in
 let e : (Fin q → ZMod 3) ≃ twistSub (q+1):=⟨fun u => ⟨Fin.snoc u (-∑ j,u j),mem_filter.mpr
   ⟨mem_univ _,by simp [Fin.sum_univ_castSucc]⟩⟩,fun w j => w.1 j.castSucc,
  fun _ => funext fun _ => by simp,fun ⟨w,h⟩ => Subtype.ext <| funext <| Fin.lastCases (by
   have s:=(c1_m1 h).2;rw [Fin.sum_univ_castSucc,add_eq_zero_iff_neg_eq] at s
   simp [s]) fun _ => by simp⟩
 rw [← Fintype.card_coe, ← Fintype.card_congr e];simp
private lemma c1_td {q} {i j : Fin q} (hij : i ≠ j) (a w : Fin q → ZMod 3) : ∑ x, a x * twistStep i
 j w x = (∑ x, a x * w x) + (a i - a j) := by
 open Finset in
 simp_rw [show ∀ x,a x*twistStep i j w x=a x*w x+(if x=i then a x else 0) -
   if x=j then a x else 0 by
  intro x;simp only [twistStep];split_ifs with p q
  exacts [(hij (p.symm.trans q)).elim,by ring1,by ring1,by ring1],
  c1_ss,c1_sa,sum_ite_eq', mem_univ,if_true];ring1
private lemma twistStep_mem {q : ℕ} {i j : Fin q} (hij : i ≠ j) {w : Fin q → ZMod 3} (hw : w ∈
 twistSub q) : twistStep i j w ∈ twistSub q := by
 open Finset in
 have h:=c1_td hij (fun _ => 1) w;simp only [one_mul,sub_self,add_zero] at h
 exact mem_filter.mpr ⟨mem_univ _,h.trans (c1_m1 hw).2⟩
private lemma zmod3_twoTwist_gap_gen {q : ℕ} (hq : 2 ≤ q) (f : (Fin q → ZMod 3) → ℝ) (hf0 : ∑ w ∈
 twistSub q, f w = 0) : ((3 : ℝ) / (q : ℝ)) * (∑ w ∈ twistSub q, f w ^ 2) ≤ ((2 : ℝ) * ((q : ℝ) *
 ((q : ℝ) - 1)))⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 ≠ p.2), ∑ w ∈
 twistSub q, (f w - f (twistStep p.1 p.2 w)) ^ 2 := by
 open Finset in
 let P:=univ.filter fun p : Fin q × _ => p.1 ≠ p.2;set W:=twistSub q
 let c (t : ZMod 3) : ℝ := match t.val with | 0 => 1 | _ => -2⁻¹
 let r (t : ZMod 3) : ℝ := match t.val with | 0 => 0 | 1 => 1 | _ => -1
 have v : c 0=1 ∧ c 1 = -2⁻¹ ∧ c 2 = -2⁻¹ ∧ r 0=0 ∧ r 1=1 ∧ r 2 = -1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
 let o : ZMod 3:=1
 have z : o+o=2 ∧ o+2=0 ∧ 2+o=0 ∧ 2+2=o ∧ 0 - o=2 ∧ 0 - 2=o ∧ o - 2=2 ∧
  2 - o=o:=⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
 have X (x y) : c (x+y)=c x*c y - 3 / 4*(r x*r y) ∧ r (x+y)=r x*c y+c x*r y ∧
   c (x - y)=c x*c y+3 / 4*(r x*r y):=by
  rcases zmod3_cases x with rfl | rfl | rfl <;> rcases zmod3_cases y with rfl | rfl | rfl <;>
   simp only [o,add_zero,zero_add,sub_self,sub_zero,z,v] <;> norm_num
 let F (k : ZMod 3 → ℝ) (g : _ → ℝ) (a : Fin q → ZMod 3) := ∑ w ∈ W,g w*k (∑ x,a x*w x)
 let N (g a):=F c g a ^ 2+3 / 4*F r g a ^ 2
 have R (g : _ → ℝ) : ∑ a,N g a=3 ^ q * ∑ u ∈ W,g u ^ 2:=by
  have H (d : Fin q → ZMod 3) : ∑ a : Fin q → ZMod 3,c (∑ x,a x*d x) =
    if d=0 then 3 ^ q else 0:=by
   split_ifs with hd; · subst hd;simp [c]
   obtain ⟨i,D⟩:=Function.ne_iff.mp hd;have K : c (d i) = -2⁻¹ := by
    rcases zmod3_cases (d i) with e | e | e;exacts [(D e).elim,e ▸ v.2.1,e ▸ v.2.2.1]
   have S (t):=Fintype.sum_equiv (Equiv.addRight fun x => if x=i then t else 0)
    (fun a => c ((∑ x,a x*d x)+t*d i)) (fun a => c (∑ x,a x*d x)) fun _ => congrArg c <|
     by simp [add_mul,ite_mul,c1_sa]
   have U:=S 1;have V:=S (-1)
   simp_rw [one_mul,neg_one_mul, ← sub_eq_add_neg,fun x y => (X x y).1,
    fun x y => (X x y).2.2] at U V
   have h:=congrArg₂ (· + ·) U V
   rw [← c1_sa] at h;simp_rw [K,show ∀ u w : ℝ, u * -2⁻¹ - w+(u * -2⁻¹ + w) = -u
    by intro _ _;ring1,sum_neg_distrib] at h;linarith
  simp_rw [show ∀ a,N g a = ∑ u ∈ W, ∑ w ∈ W,g u*g w*c (∑ x,a x*(u - w) x) by
   intro;simp_rw [N,F,sq (∑ _ ∈ _,_),sum_mul,mul_sum, ← c1_sa,Pi.sub_apply,mul_sub,c1_ss,
    fun x y => (X x y).2.2]
   exact c1_sr fun _ _ => c1_sr fun _ _ => by ring1]
  rw [sum_comm,mul_sum];refine c1_sr fun u hu => ?_
  rw [sum_comm,sum_eq_single u (fun w _ e => by
    rw [← mul_sum,H,if_neg (sub_ne_zero.mpr e.symm),mul_zero]) fun h => (h hu).elim, ← mul_sum,
   H,sub_self,if_pos rfl,mul_comm,sq]
 have L : ∀ p ∈ P,3 ^ q*(∑ w ∈ W,(f w - f (twistStep p.1 p.2 w)) ^ 2) =
   ∑ a,(if a p.1=a p.2 then 0 else 3)*N f a:=fun ⟨i,j⟩ hp => by
  have J : i ≠ j:=(c1_m1 hp).2
  have I {x y : Fin q} (h : x ≠ y) (w) : twistStep y x (twistStep x y w)=w:=funext fun _ => by
   simp only [twistStep];split_ifs <;> simp_all
  let g (w):=f w - f (twistStep i j w);rw [← R g];refine c1_sr fun a _ => ?_
  let d:=a j - a i
  have S (k : ZMod 3 → ℝ) : (∑ w ∈ W,f (twistStep i j w)*k (∑ x,a x*w x)) =
    ∑ w ∈ W,f w*k ((∑ x,a x*w x)+d) :=
   sum_bij (fun w _ => twistStep i j w) (fun _ => twistStep_mem J)
    (fun u _ w _ h => by rw [← I J u, ← I J w,h])
    (fun w h => ⟨_,twistStep_mem J.symm h,I J.symm w⟩)
    fun _ _ => congrArg (f _*k ·) (by rw [c1_td J];dsimp only [d];ring1)
  have E (k u e) (h : ∀ s,k (s+d)=k s*c d - e*(u s*r d)) : F k g a =
    (1 - c d)*F k f a+e*r d*F u f a:=by
   simp_rw [F,g,sub_mul,c1_ss,S k,h,mul_sum, ← c1_ss, ← c1_sa]
   exact c1_sr fun _ _ => by ring1
  dsimp only [N];rw [E c r (3 / 4) fun s => (X s d).1,E r c (-1) fun s =>
    by linarith [(X s d).2.1], ← show (1 - c d) ^ 2+3 / 4*r d ^ 2 =
     if a i=a j then 0 else 3 by
    have n2 : (2 : ZMod 3) ≠ 0:=fun h => by cases h
    simp only [show (a i=a j) ↔ d=0 from eq_comm.trans sub_eq_zero.symm]
    rcases zmod3_cases d with e | e | e <;> simp only [e,v,one_ne_zero,n2, ↓reduceIte] <;>
     norm_num];ring1
 have G : 6*(q - 1)*(∑ a,N f a) ≤
   3 ^ q * ∑ p ∈ P, ∑ w ∈ W,(f w - f (twistStep p.1 p.2 w)) ^ 2:=by
  rw [mul_sum,mul_sum,c1_sr L,sum_comm];refine sum_le_sum fun a _ => ?_
  rw [← sum_mul];by_cases hc : ∀ i j,a i=a j
  · have z : ∀ w ∈ W, ∑ x,a x*w x=0:=fun _ h => by
     simp_rw [fun x => hc x ⟨0,by omega⟩, ← mul_sum,(c1_m1 h).2,mul_zero]
    simp only [N,show F c f a=0 from
     (c1_sr (g:=f) fun w h => by rw [z w h];exact mul_one _).trans hf0,
     show F r f a=0 from sum_eq_zero fun w h => by rw [z w h];exact mul_zero _];norm_num
  · refine c1_mr ?_ (by dsimp only [N];positivity)
    obtain ⟨i,j,J⟩ : ∃ i j,a i ≠ a j:=by
     by_contra e;exact hc fun x y => Classical.not_not.mp fun k => e ⟨x,y,k⟩
    let A:=univ.filter (a · = a i);let B:=univ.filter (¬a · = a i)
    let Q:=P.filter fun p => ¬a p.1=a p.2
    have C:=card_le_card (s:=A ×ˢ B ∪ B ×ˢ A) (t:=Q) fun p h => by
     simp only [Q,P,A,B,mem_union,mem_product,mem_filter,mem_univ,true_and] at h ⊢
     exact h.elim (fun ⟨u,w⟩ => ⟨fun e => w (e ▸ u),fun e => w (e ▸ u)⟩)
      fun ⟨w,u⟩ => ⟨fun e => w (e.symm ▸ u),fun e => w (e.symm ▸ u)⟩
    rw [card_union_of_disjoint (disjoint_left.mpr fun _ u w => by
     simp only [A,B,mem_product,mem_filter] at u w;exact w.1.2 u.1.2),card_product,
     card_product] at C
    have : (1 : ℝ) ≤ A.card:=mod_cast card_pos.mpr ⟨i,by simp [A]⟩
    have : (1 : ℝ) ≤ B.card:=mod_cast card_pos.mpr ⟨j,by simp [B,J.symm]⟩
    have : (A.card : ℝ)+B.card=q:=mod_cast (card_filter_add_card_filter_not _).trans
     (card_fin q)
    have : 2*(A.card : ℝ)*B.card ≤ Q.card:=mod_cast (by linarith : 2*A.card*B.card ≤ _)
    simp only [sum_ite,sum_const_zero,zero_add,c1_sc];nlinarith
 rw [R f] at G;have : (2 : ℝ) ≤ q:=mod_cast hq
 rw [le_inv_mul_iff₀ (mul_pos zero_lt_two (mul_pos (by linarith) (by linarith))),
  show 2*((q : ℝ)*(q - 1))*(3 / q * ∑ w ∈ W,f w ^ 2)=6*(q - 1) * ∑ w ∈ W,f w ^ 2 by
   have : (q : ℝ) ≠ 0:=by linarith
   field_simp;ring1]
 exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < (3 : ℝ) ^ q)
private noncomputable def subgAvg {G : Type} [Group G] (M : Subgroup G) [Fintype (M : Set G)] (f : G
 → ℝ) (g : G) : ℝ := (Nat.card M : ℝ)⁻¹ * ∑ m ∈ (M : Set G).toFinset, f (g * m)
private lemma subgAvg_right_inv {G : Type} [Group G] (M : Subgroup G) [Fintype (M : Set G)] (f : G →
 ℝ) (g : G) {u : G} (hu : u ∈ M) : subgAvg M f (g * u) = subgAvg M f g :=
 congrArg ((Nat.card M : ℝ)⁻¹ * ·) <| Finset.sum_bij (fun m _ => u * m)
  (fun _ h => c1_mt.mpr (mul_mem hu (c1_mt.mp h)))
  (fun _ _ _ _ => mul_left_cancel) (fun m h => ⟨u⁻¹ * m, c1_mt.mpr (mul_mem (inv_mem hu)
   (c1_mt.mp h)), by simp⟩)
  fun _ _ => congrArg f (mul_assoc _ _ _)
private lemma c1_am {G} [Group G] {H M : Subgroup G} [Fintype (M : Set G)]
 (hN : ∀ h ∈ H, ∀ m ∈ M, h⁻¹ * m * h ∈ M) (f g) {s} (hs : s ∈ H) :
 subgAvg M f (g * s) = subgAvg M (f <| · * s) g :=
 congrArg ((Nat.card M : ℝ)⁻¹ * ·) <| Finset.sum_bij (fun m _ => s * m * s⁻¹)
  (fun m h => c1_mt.mpr (by simpa using hN s⁻¹ (inv_mem hs) m (c1_mt.mp h)))
  (fun _ _ _ _ h => by simpa [mul_assoc] using congrArg (s⁻¹ * · * s) h)
  (fun m h => ⟨s⁻¹ * m * s, c1_mt.mpr (hN s hs m (c1_mt.mp h)), by group⟩) fun _ _ => by group
private lemma subgAvg_orth_split {G : Type} [Group G] (H M : Subgroup G) [Fintype (H : Set G)]
 [Fintype (M : Set G)] (hMH : M ≤ H) (f : G → ℝ) : (∑ g ∈ (H : Set G).toFinset, f g ^ 2) = (∑ g ∈ (H
 : Set G).toFinset, (f g - subgAvg M f g) ^ 2) + (∑ g ∈ (H : Set G).toFinset, subgAvg M f g ^ 2) ∧
 (∑ g ∈ (H : Set G).toFinset, subgAvg M f g = ∑ g ∈ (H : Set G).toFinset, f g) ∧ (∀ g : G, subgAvg M
 (fun x => f x - subgAvg M f x) g = 0) := by
 open Finset in
 have hM:=(c1_sp M).2.ne'; let Z:=(H : Set G).toFinset
 have hs (φ : G → ℝ) : (Nat.card M : ℝ)⁻¹ * (∑ m ∈ (M : Set G).toFinset, ∑ g ∈ Z,
   φ (g*m)) = ∑ g ∈ Z, φ g:=by
  rw [c1_sr fun _ h => c1_rm H (hMH (c1_mt.mp h)) φ, c1_sc, ← c1_ns M,c1_il hM]
 have hc : ∑ g ∈ Z,f g*subgAvg M f g = ∑ g ∈ Z,subgAvg M f g ^ 2:=by
  rw [← hs fun x => f x*subgAvg M f x,c1_sr fun _ h => c1_sr fun g _ => by
   rw [subgAvg_right_inv M f g (c1_mt.mp h)],sum_comm,mul_sum]
  exact c1_sr fun _ _ => by rw [← sum_mul, ← mul_assoc,sq];rfl
 refine ⟨by dsimp only [Z] at hc;simp_rw [sub_sq,c1_sa,c1_ss,mul_assoc, ← mul_sum,hc];ring1,
  by simp_rw [subgAvg, ← mul_sum];rw [sum_comm];exact hs f,fun g => ?_⟩
 rw [subgAvg,c1_ss,c1_sr (g:=fun _ => subgAvg M f g) fun _ h => subgAvg_right_inv M
  f g (c1_mt.mp h),c1_sc, ← c1_ns M,mul_sub,c1_il hM,sub_eq_zero];rfl
private lemma subgAvg_dirichlet_split {G : Type} [Group G] (H M : Subgroup G) [Fintype (H : Set G)]
 [Fintype (M : Set G)] (hMH : M ≤ H) (hMN : ∀ h ∈ H, ∀ m ∈ M, h⁻¹ * m * h ∈ M) {s : G} (hs : s ∈ H)
 (f : G → ℝ) : (∑ g ∈ (H : Set G).toFinset, (f g - f (g * s)) ^ 2) = (∑ g ∈ (H : Set G).toFinset,
 ((f g - subgAvg M f g) - (f (g * s) - subgAvg M f (g * s))) ^ 2) + (∑ g ∈ (H : Set G).toFinset,
 (subgAvg M f g - subgAvg M f (g * s)) ^ 2) := by
 have ha (g) : subgAvg M (fun x => f x - f (x*s)) g=subgAvg M f g - subgAvg M f (g*s):=by
  rw [c1_am hMN f g hs,subgAvg,c1_ss,mul_sub];rfl
 simpa only [ha,sub_sub_sub_comm] using (subgAvg_orth_split H M hMH fun x => f x - f (x*s)).1
private lemma word_dirichlet_le {G : Type} [Group G] (H : Subgroup G) [Fintype (H : Set G)] (f : G →
 ℝ) : ∀ (L : List G), (∀ s ∈ L, s ∈ H) → (∑ g ∈ (H : Set G).toFinset, (f g - f (g * L.prod)) ^ 2) ≤
 (L.length : ℝ) * (L.map fun s => ∑ g ∈ (H : Set G).toFinset, (f g - f (g * s)) ^ 2).sum
  | [], _ | [_], _ => by simp
  | s :: b :: r, hL => by
   let t := b :: r; set k := (t.length : ℝ); have hk : 0 < k := c1_cp (by simp [t])
   let D (u) := ∑ g ∈ (H : Set G).toFinset, (f g - f (g * u)) ^ 2
   have hs := Finset.sum_le_sum (s := (H : Set G).toFinset) fun g _ =>
    show k * (f g - f (g * (s :: t).prod)) ^ 2 ≤ k * (k + 1) * (f g - f (g * s)) ^ 2 +
     (k + 1) * (f (g * s) - f (g * s * t.prod)) ^ 2 by
     rw [List.prod_cons, ← mul_assoc]
     nlinarith [sq_nonneg (k * (f g - f (g * s)) - (f (g * s) - f (g * s * t.prod)))]
   simp_rw [c1_sa, ← Finset.mul_sum, c1_rm H (hL s (.head _))
    fun x => (f x - f (x * t.prod)) ^ 2] at hs
   have hm := c1_ml (word_dirichlet_le H f t fun _ h => hL _ (.tail s h))
    (by positivity : 0 ≤ k + 1)
   set R := (t.map D).sum
   change k * D (s :: t).prod ≤ k * (k + 1) * D s + (k + 1) * D t.prod at hs
   change (k + 1) * D t.prod ≤ (k + 1) * (k * R) at hm
   change D (s :: t).prod ≤ ((t.length + 1 : ℕ) : ℝ) * (D s + R); rw [Nat.cast_add_one]
   refine le_of_mul_le_mul_left ?_ hk
   linarith [show k * ((k + 1) * (D s + R)) = k * (k + 1) * D s + (k + 1) * (k * R) by ring1]
private lemma finite_entropy_le_log_mul_var {α : Type} (X : Finset α) (hX : 2 ≤ X.card)
  (f : α → ℝ) :
  let m2 : ℝ := (X.card : ℝ)⁻¹ * ∑ x ∈ X, f x ^ 2
  let mu : ℝ := (X.card : ℝ)⁻¹ * ∑ x ∈ X, |f x|
  (X.card : ℝ)⁻¹ * (∑ x ∈ X, f x ^ 2 * Real.log (f x ^ 2 / m2)) ≤
   (12 + 4 * Real.log (X.card : ℝ)) * ((X.card : ℝ)⁻¹ * ∑ x ∈ X, (|f x| - mu) ^ 2) := by
 open Finset Real in
 intro a b; set M := (X.card : ℝ); have d : 0 < M := c1_cp (by omega)
 have k := log_nonneg (Nat.one_le_cast.mpr (by omega) : (1 : ℝ) ≤ M)
 set L := 12+4*log M; rw [mul_left_comm, mul_le_mul_iff_right₀ (inv_pos.mpr d)]
 rcases eq_or_lt_of_le (mul_nonneg (by positivity) (c1_sn _ _) : 0 ≤ a)
  with h0 | E
 · rw [sum_eq_zero fun x h => by simp [(sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
    ((mul_eq_zero.mp h0.symm).resolve_left (inv_ne_zero d.ne')) x h]]
   exact mul_nonneg (by linarith) (c1_sn X (|f ·| - b))
 set r := sqrt a; have D := sqrt_pos.mpr E; have q := sq_sqrt E.le
 let g (x) := |f x| / r; set v := M⁻¹ * ∑ x ∈ X, g x; set w := v ^ 2
 have t (x) : g x ^ 2=f x ^ 2 / a := by rw [div_pow, sq_abs, q]
 have u : ∑ x ∈ X, g x ^ 2=M := by
  simp_rw [t, div_eq_mul_inv, ← sum_mul]
  rw [show _=M*a from (mul_inv_cancel_left₀ d.ne' _).symm, mul_inv_cancel_right₀ E.ne']
 have y : ∑ x ∈ X, (g x - v) ^ 2=M*(1 - w) := by
  simp_rw [sub_sq, c1_sa, c1_ss, mul_assoc, ← mul_sum, ← sum_mul, u,
   show _=M*v from (mul_inv_cancel_left₀ d.ne' _).symm, c1_sc, w]; ring1
 have P : 0 ≤ v := mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
 have Q : v ≤ 1 := by
  nlinarith [show w=v ^ 2 by rfl, nonneg_of_mul_nonneg_right
   (show 0 ≤ M*(1 - w) from y ▸ c1_sn X (g · - v)) d]
 have B {x} (h : x ∈ X) (p : 0 < g x ^ 2) : log (g x ^ 2) ≤ log M :=
  log_le_log p (u ▸ single_le_sum (fun _ _ => sq_nonneg _) h)
 rw [show ∑ x ∈ X, f x ^ 2*log (f x ^ 2 / a)=a * ∑ x ∈ X, g x ^ 2*log (g x ^ 2) by
   rw [mul_sum]; exact c1_sr fun _ _ => by rw [t, ← mul_assoc, mul_div_cancel₀ _ E.ne'],
  show ∑ x ∈ X, (|f x| - b) ^ 2=a * ∑ x ∈ X, (g x - v) ^ 2 by
   have V : r*v=b := by
    rw [mul_left_comm, mul_sum]; exact congrArg _ (c1_sr fun _ _ => mul_div_cancel₀ _ D.ne')
   rw [mul_sum]; refine c1_sr fun x _ => ?_
   rw [← V, show |f x| = r*g x from (mul_div_cancel₀ _ D.ne').symm, ← mul_sub, mul_pow, q],
  mul_left_comm, mul_le_mul_iff_right₀ E]
 by_cases H : 1 / 4 ≤ 1 - w
 · refine (sum_le_sum (g := (g · ^ 2*log M)) fun x h => ?_).trans (by
    rw [← sum_mul, u, y]; nlinarith [c1_ml H (mul_nonneg d.le k)])
   rcases eq_or_lt_of_le (sq_nonneg (g x)) with e | p; · simp [← e]
   exact c1_ml (B h p) p.le
 · have z : 0 < w := by linarith
   have N : -log w ≤ 1 / 3 := by
    have := log_le_sub_one_of_pos (inv_pos.mpr z); rw [log_inv] at this
    linarith [(inv_le_iff_one_le_mul₀ z).mpr (by linarith : 1 ≤ 4 / 3*w)]
   have S := sum_le_sum (s := X) fun x hx => show g x ^ 2*log (g x ^ 2 / w) - (g x ^ 2 - w) ≤
     L*(g x - v) ^ 2 by
    rcases eq_or_lt_of_le (by positivity : 0 ≤ g x) with e | p; · simp [← e]; nlinarith
    have c := sq_pos_of_pos p; by_cases R : g x ≤ 2
    · have := c1_ml (log_le_sub_one_of_pos (div_pos c z)) c.le
      have : g x ^ 2*(g x ^ 2 / w - 1) - (g x ^ 2 - w)=(g x+v) ^ 2 / w*(g x - v) ^ 2 := by
       have : v ≠ 0 := fun e => z.ne' (by simp [w, e]); dsimp only [w]; field_simp; ring1
      linarith [c1_mr ((div_le_iff₀ z).mpr (by
       nlinarith [mul_nonneg k z.le] : (g x+v) ^ 2 ≤ L*w)) (sq_nonneg (g x - v))]
    · rw [log_div c.ne' z.ne']; have := B hx c; have : w ≤ g x ^ 2 := by nlinarith
      linarith [sq_nonneg (g x - v), c1_ml (by linarith :
       log (g x ^ 2) - log w ≤ log M+1 / 3) c.le, c1_mr
       (show g x ^ 2 ≤ 4*(g x - v) ^ 2 by
        nlinarith [mul_nonneg (by linarith : 0 ≤ g x - 2*v) (by linarith : 0 ≤ 3*g x - 2*v)])
       (by linarith : 0 ≤ log M+1 / 3)]
   rw [← mul_sum, c1_ss, c1_sr fun x _ => show g x ^ 2*log (g x ^ 2 / w) =
     g x ^ 2*log (g x ^ 2) - g x ^ 2*log w by
      rcases eq_or_ne (g x ^ 2) 0 with e | e; · simp [e]
      rw [log_div e z.ne', mul_sub], c1_ss, ← sum_mul, c1_ss, c1_sc,
    u] at S
   nlinarith [c1_ml (log_le_sub_one_of_pos z) d.le]
private noncomputable def subgRms {G : Type} [Group G] (M : Subgroup G) [Fintype (M : Set G)] (f : G
 → ℝ) (g : G) : ℝ := Real.sqrt ((Nat.card M : ℝ)⁻¹ * ∑ m ∈ (M : Set G).toFinset, f (g * m) ^ 2)
private lemma subgRms_sq {G : Type} [Group G] (M : Subgroup G) [Fintype (M : Set G)] (f : G → ℝ) (g
 : G) : subgRms M f g ^ 2 = (Nat.card M : ℝ)⁻¹ * ∑ m ∈ (M : Set G).toFinset, f (g * m) ^ 2 :=
 Real.sq_sqrt (mul_nonneg (by positivity) (c1_sn _ (f <| g * ·)))
private lemma subgRms_right_inv {G : Type} [Group G] (M : Subgroup G) [Fintype (M : Set G)] (f : G →
 ℝ) (g : G) {u : G} (hu : u ∈ M) : subgRms M f (g * u) = subgRms M f g :=
 congrArg Real.sqrt (subgAvg_right_inv M (f · ^ 2) g hu)
private lemma subgRms_dirichlet_le {G : Type} [Group G] (H M : Subgroup G) [Fintype (H : Set G)]
 [Fintype (M : Set G)] (hMH : M ≤ H) (hMN : ∀ h ∈ H, ∀ m ∈ M, h⁻¹ * m * h ∈ M) {s : G} (hs : s ∈ H)
 (f : G → ℝ) : ∑ g ∈ (H : Set G).toFinset, (subgRms M f g - subgRms M f (g * s)) ^ 2 ≤ ∑ g ∈ (H :
 Set G).toFinset, (f g - f (g * s)) ^ 2 := by
 open Finset in
 set c:=(Nat.card M : ℝ)⁻¹; let Z:=(M : Set G).toFinset
 refine (sum_le_sum (g:=fun g => c * ∑ m ∈ Z,(f (g*m) - f (g*m*s)) ^ 2) fun g _ =>
  ?_).trans_eq (by
   rw [← mul_sum,sum_comm,c1_sr fun _ h => c1_rm H (hMH (c1_mt.mp h)) fun x =>
    (f x - f (x*s)) ^ 2,c1_sc, ← c1_ns,
    c1_il (c1_sp M).2.ne'])
 let R:=subgRms M f;have s0 : R g ^ 2=c * ∑ m ∈ Z,f (g*m) ^ 2:=subgRms_sq M f g
 have sh : R (g*s) ^ 2=c * ∑ m ∈ Z,f (g*m*s) ^ 2 :=
  (subgRms_sq M f _).trans (c1_am hMN (f · ^ 2) g hs)
 have h1:=sum_mul_sq_le_sq_mul_sq Z (|f <| g * ·|) (|f <| g * · * s|)
 simp_rw [sq_abs, ← abs_mul] at h1
 have : c*(∑ m ∈ Z,f (g*m)*f (g*m*s)) ≤ R g*R (g*s) :=
  (c1_ml (sum_le_sum fun _ _ => le_abs_self _) (by positivity)).trans <| le_of_sq_le_sq
   (by rw [mul_pow,mul_pow,s0,sh];linarith [c1_ml h1 (sq_nonneg c)])
   (by unfold R subgRms;positivity)
 simp_rw [sub_sq,c1_sa,c1_ss,show ∀ m,2*f (g*m)*f (g*m*s) =
  2*(f (g*m)*f (g*m*s)) by intro;ring1, ← mul_sum]
 rw [mul_add,mul_sub,mul_left_comm, ← s0, ← sh];linarith
private lemma finsum_finite_eq_sum {α : Type} {A : Set α} (hA : A.Finite) (φ : α → ℝ) : (∑ᶠ x : A, φ
 x.1) = ∑ x ∈ hA.toFinset, φ x := by
 have _:=hA.fintype;rw [c1_fs A φ];congr 1;ext;simp
private lemma natCard_finite_eq {α : Type} {A : Set α} (hA : A.Finite) : Nat.card A =
 hA.toFinset.card := (Nat.card_coe_set_eq A).trans (Set.ncard_eq_toFinset_card A hA)
private lemma c1_mb {n} (H : Subgroup (c1_P n)) (S : Set (c1_P n)) (hS : 0 < Nat.card S)
 (hSH : S ⊆ H) : BddBelow {r | ∃ f, (∃ g : H, f g.1 ≠ 0) ∧ r = ((Nat.card H : ℝ)⁻¹ *
  ∑ᶠ g : H, f g.1 * cayleyAdjOp n S f g.1) / cayleySecondMoment n H f} := ⟨-1, by
 open Finset in
 cases c1_nf (H : Set (c1_P n)); cases c1_nf S; rintro _ ⟨f, ⟨g, hg⟩, rfl⟩
 let T := (H : Set (c1_P n)).toFinset
 have iH := inv_pos.mpr (c1_sp H).2; have pS : (0 : ℝ) < Nat.card S := c1_cp hS
 rw [c1_sm, le_div_iff₀ (mul_pos iH (sum_sq_pos_of_exists _ f ⟨_, c1_mt.mpr g.2, hg⟩)), c1_aj,
  neg_one_mul, ← mul_neg, mul_le_mul_iff_right₀ iH, le_inv_mul_iff₀ pS]
 have hs := sum_le_sum (s := S.toFinset) fun s m => show -(∑ x ∈ T, f x ^ 2) ≤
   ∑ x ∈ T, f x * f (x * s) by
  have q := c1_sn T fun x => f x + f (x * s)
  dsimp only [T] at q; simp_rw [add_sq, c1_sa, mul_assoc, ← mul_sum,
   c1_rm H (hSH (c1_mt.mp m)) (f · ^ 2)] at q
  linarith
 rw [c1_sc, ← c1_nc S] at hs; linarith⟩
private lemma cayley_tv_le_of_gap (n : ℕ) (H : Subgroup (Equiv.Perm (Sticker n))) (S : Set
 (Equiv.Perm (Sticker n))) (hH : 2 ≤ Nat.card H) (hS : 0 < Nat.card S) (hSH : S ⊆ (H : Set
 (Equiv.Perm (Sticker n)))) (hSym : ∀ s ∈ S, s⁻¹ ∈ S) {γ : ℝ} (hγ0 : 0 < γ) (hγle : γ ≤
 cayleySpectralGap n H S) (hlmin : -(1 - γ) ≤ cayleyMinEigenvalue n H S) (hγ1 : γ ≤ 1) (t : ℕ) : 4 *
 cayleyTVDist n H S t ^ 2 ≤ (Nat.card H : ℝ) * Real.exp (-2 * γ * (t : ℝ)) := by
 open Finset in
 cases c1_nf (H : Set (c1_P n));cases c1_nf S;classical
 have _:=hH;have _:=hγ0;let T:=(H : Set (c1_P n)).toFinset
 set z:=(Nat.card S : ℝ);let Z:=S.toFinset
 have Y:=(c1_sp H).2;have X : 0 < z:=c1_cp hS
 let P:=cayleyAdjOp n S;let Q (u : _ → ℝ) := ∑ g ∈ T,u g ^ 2
 let I (u v : _ → ℝ) := ∑ g ∈ T,u g*v g
 have hP (f g) : P f g=z⁻¹ * ∑ s ∈ Z,f (g*s):=congrArg (_ * ·) (c1_fs S (f <| g * ·))
 have B (w : _ → ℝ) : ∑ s ∈ Z,w s⁻¹ = ∑ s ∈ Z,w s :=
  sum_bij (fun s _ => s⁻¹) (fun s h => c1_mt.mpr (hSym s (c1_mt.mp h)))
   (fun _ _ _ _ h => inv_injective h)
   (fun s h => ⟨s⁻¹, c1_mt.mpr (hSym s (c1_mt.mp h)),inv_inv s⟩) fun _ _ => rfl
 have K (u v) : I u (P v)=z⁻¹ * ∑ s ∈ Z, ∑ g ∈ T,u g*v (g*s):=by
  simp_rw [I,hP,mul_left_comm (u _), ← mul_sum,mul_sum];rw [sum_comm]
 have A (u v) : I u (P v)=I (P u) v:=by
  rw [show I (P u) v=I v (P u) by simp_rw [I,mul_comm],K,K, ← B fun s => ∑ g ∈ T,
   v g*u (g*s)];exact congrArg (z⁻¹ * ·) (c1_sr fun s h => by
   simpa [mul_comm] using c1_rm H (hSH (c1_mt.mp h)) fun x => u (x*s⁻¹)*v x)
 have P0 {f} (h0 : ∑ g ∈ T,f g=0) : ∑ g ∈ T,P f g=0:=by
  simp_rw [hP, ← mul_sum];rw [sum_comm,c1_sr fun _ h => (c1_rm H (hSH (c1_mt.mp h))
    f).trans h0,sum_const_zero,mul_zero]
 have O {f} (h0 : ∑ g ∈ T,f g=0) : |I f (P f)| ≤ (1 - γ)*Q f:=by
  rcases eq_or_lt_of_le (c1_sn _ _ : 0 ≤ Q f) with q | q
  · have h : I f (P f) ^ 2 ≤ Q f*Q (P f):=sum_mul_sq_le_sq_mul_sq T f (P f)
    dsimp only [Q] at q h;rw [← q,zero_mul] at h
    simp [sq_eq_zero_iff.mp (h.antisymm (sq_nonneg _)),Q, ← q]
  obtain ⟨g,hg,e⟩:=exists_ne_zero_of_sum_ne_zero q.ne'
  have w : ∃ g : H,f g.1 ≠ 0:=⟨⟨g,c1_mt.mp hg⟩,fun h => e (by simp [h])⟩
  have g1:=hγle.trans <| csInf_le (c1_gb H S) ⟨f,by rwa [c1_fg H],w,rfl⟩
  rw [c1_ry H S Y f,le_div_iff₀ (mul_pos X q),
   dirichlet_eq_inner_of_symm H _ (fun _ h => hSH (c1_mt.mp h)) f, ← c1_nc S] at g1
  have l1:=hlmin.trans <| csInf_le (c1_mb H S hS hSH) ⟨f,w,rfl⟩
  rw [c1_sm,le_div_iff₀ (mul_pos (inv_pos.mpr Y) q),mul_left_comm,
   mul_le_mul_iff_right₀ (inv_pos.mpr Y),c1_fg H fun x => f x*P f x,neg_mul] at l1
  refine abs_le.mpr ⟨l1, ?_⟩;rw [K,inv_mul_le_iff₀ X];change γ * (_*Q f) ≤ _*Q f - _ at g1
  linarith [show z*((1 - γ)*Q f)=z*Q f - γ * (z*Q f) by ring1]
 have N {f} (h0 : ∑ g ∈ T,f g=0) : Q (P f) ≤ (1 - γ) ^ 2*Q f:=by
  have M (a : ℝ) : 2*a*Q (P f) ≤ (1 - γ)*(a ^ 2*Q f+Q (P f)):=by
   let u (e : ℝ) (g):=a*f g+e*P f g
   have hb (e):=O (f:=u e) (by simp [u,c1_sa, ← mul_sum,h0,P0 h0])
   have h1 : I (u 1) (P (u 1)) - I (u (-1)) (P (u (-1)))=2*a*(I f (P (P f))+Q (P f)):=by
    simp_rw [I,Q,show ∀ e g,P (u e) g=a*P f g+e*P (P f) g by
     intro _ _;simp only [hP,u,c1_sa, ← mul_sum];ring1,u,mul_add,mul_sum, ← c1_sa,
     ← c1_ss];exact c1_sr fun _ _ => by ring1
   rw [A f (P f),show I (P f) (P f)=Q (P f) by simp_rw [I,Q,sq]] at h1
   have h2 : Q (u 1)+Q (u (-1))=2*(a ^ 2*Q f+Q (P f)):=by
    simp_rw [Q,u,mul_add,mul_sum, ← c1_sa];exact c1_sr fun _ _ => by ring1
   linarith [(abs_le.mp (hb 1)).2,(abs_le.mp (hb (-1))).1,congrArg ((1 - γ) * ·) h2]
  rcases eq_or_lt_of_le (by linarith : 0 ≤ 1 - γ) with c | c
  · have h:=M 1;rw [← c] at h ⊢; linarith
  · exact le_of_mul_le_mul_left (by linarith [M (1 - γ)]) c
 set D:=(Nat.card H : ℝ)⁻¹; let W:=cayleyWalkLaw n S;let d (m g):=W m g - D
 have E (m) : (∑ g ∈ T,d m g=0) ∧ Q (d m) ≤ ((1 - γ) ^ 2) ^ m:=by
  induction m with
  | zero =>
   refine ⟨by dsimp only [d,D];rw [c1_ss,c1_sc, ← c1_ns H,mul_inv_cancel₀ Y.ne'];simp [T,
    W,cayleyWalkLaw], ?_⟩
   dsimp only [Q];simp_rw [show ∀ g,d 0 g ^ 2=(if g=1 then 1 - 2*D else 0)+D ^ 2 by
    intro;dsimp only [d,W,cayleyWalkLaw];split_ifs <;> ring1]
   rw [c1_sa,sum_ite_eq', if_pos (c1_mt.mpr (one_mem _)),c1_sc,
    ← c1_ns H,pow_zero]
   dsimp only [D];rw [sq,mul_inv_cancel_left₀ Y.ne'];linarith [inv_pos.mpr Y]
  | succ m ih =>
   rw [show d (m+1)=P (d m) from funext fun g => by
    dsimp only [d];rw [hP];dsimp only [W];rw [cayleyWalkLaw,c1_fs S (W m <| g * ·⁻¹),
     B (W m <| g * ·),c1_ss,
     c1_sc, ← c1_nc S,mul_sub,c1_il X.ne'],pow_succ']
   exact ⟨P0 ih.1,(N ih.1).trans (c1_ml ih.2 (sq_nonneg _))⟩
 have cs:=sum_mul_sq_le_sq_mul_sq T (fun _ => 1) (|d t ·|)
 simp only [one_mul,one_pow,sq_abs,c1_sc,mul_one] at cs;rw [← c1_ns H] at cs
 rw [cayleyTVDist,c1_fg H (|d t ·|),show 4*(2⁻¹ * ∑ g ∈ T, |d t g|) ^ 2 =
  (∑ g ∈ T, |d t g|) ^ 2 by ring1]
 refine cs.trans (c1_ml ((E t).2.trans ?_) Y.le)
 rw [← pow_mul,show -2 * γ * t=(2*t : ℕ) * -γ by push_cast;ring1,Real.exp_nat_mul]
 exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-γ)]) _
private lemma color_tv_counting_lower (n : ℕ) (S : Set (Equiv.Perm (Sticker n))) (hS : 0 < Nat.card
 S) (hSC : ∀ c ∈ ColorConfigs n, ∀ s ∈ S, colorStep n c s⁻¹ ∈ ColorConfigs n) (h0C : solvedColoring
 n ∈ ColorConfigs n) (t : ℕ) : 1 - ((Nat.card S : ℝ) ^ t) / (Nat.card (ColorConfigs n) : ℝ) ≤
 colorTVDist n S t := by
 open Finset in
 cases c1_nf (c1_C n);cases c1_nf S;classical
 let C:=(c1_C n).toFinset
 have Y : (0 : ℝ) < Nat.card (c1_C n):=c1_nc (c1_C n) ▸
  c1_cp (card_pos.mpr ⟨_,c1_mt.mpr h0C⟩)
 let W:=colorWalkLaw n S
 have sp (r) : ∃ A : Finset _,A.card ≤ Nat.card S ^ r ∧ ∀ c ∈ C,c ∉ A → W r c=0:=by
  induction r with
  | zero => exact ⟨{c1_0 n},by simp,fun _ _ h => if_neg (notMem_singleton.mp h)⟩
  | succ m ih =>
   rcases ih with ⟨A,hc,h0⟩;refine ⟨A.biUnion fun a => S.toFinset.image (c1_K n a),
    card_biUnion_le.trans <| (sum_le_sum fun _ _ => card_image_le).trans (by
     rw [sum_const, ← c1_nc S,smul_eq_mul,pow_succ];exact Nat.mul_le_mul_right _ hc),
    fun c hC hn => ?_⟩
   dsimp only [W];rw [colorWalkLaw,c1_fs S (W m <| c1_K n c ·⁻¹)]
   exact mul_eq_zero_of_right _ (sum_eq_zero fun s hs => h0 _ (c1_mt.mpr (hSC c (c1_mt.mp hC) s
    (c1_mt.mp hs))) fun q => hn <| mem_biUnion.mpr ⟨_,q,mem_image.mpr ⟨s,hs,
     by ext;simp [colorStep]⟩⟩)
 have pr (r) : ∑ c ∈ C,W r c=1:=by
  induction r with
  | zero => simp [C,W,colorWalkLaw,h0C]
  | succ m ih =>
   dsimp only [W];simp_rw [colorWalkLaw,
    fun c => c1_fs S (colorWalkLaw n S m <| colorStep n c ·⁻¹)]
   rw [← mul_sum,sum_comm,c1_sr fun s hs => show (∑ c ∈ C,W m (c1_K n c s⁻¹))=1 by
    have i : Function.Injective (c1_K n · s⁻¹):=fun _ _ h => funext fun u =>
     by simpa [colorStep] using congrFun h (s u)
    rw [← sum_image i.injOn,eq_of_subset_of_card_le (image_subset_iff.mpr fun x hx =>
     c1_mt.mpr (hSC x (c1_mt.mp hx) s (c1_mt.mp hs))) (c1_ci _ i).ge,ih],c1_sc, ← c1_nc S,
    mul_one,inv_mul_cancel₀ (c1_cp hS).ne']
 obtain ⟨A,ac,a0⟩:=sp t;rw [div_eq_mul_inv];set u:=(Nat.card (c1_C n) : ℝ)⁻¹
 rw [colorTVDist,c1_fs (c1_C n) (|W t · - u|)]
 have hs:=sum_le_sum (s:=C) fun c hc => show W t c+u - (if c ∈ A then 2*u else 0) ≤
   |W t c - u| by
  split_ifs with h; · linarith [le_abs_self (W t c - u)]
  simp [a0 c hc h,u]
 simp_rw [c1_ss,c1_sa,pr t,c1_sc,C, ← c1_nc (c1_C n), ← sum_filter,c1_sc] at hs
 rw [show (Nat.card (c1_C n) : ℝ)*u=1 from mul_inv_cancel₀ Y.ne', mul_left_comm] at hs
 have : ((C.filter (· ∈ A)).card : ℝ) ≤ Nat.card S ^ t :=
  mod_cast (card_le_card (s:=C.filter (· ∈ A)) fun _ h => (c1_m1 h).2).trans ac
 linarith [c1_mr this (inv_nonneg.mpr Y.le : 0 ≤ u)]
private lemma c1_cb {n} [Fintype (c1_R n : Set (c1_P n))] [DecidableEq (Sticker n → Fin 6)] (c)
 {s} (hs : s ∈ c1_R n) (w : c1_P n → ℝ) :
 ∑ g ∈ (c1_R n : Set (c1_P n)).toFinset with c1_K n (c1_0 n) g = c, w g =
  ∑ g ∈ (c1_R n : Set (c1_P n)).toFinset with c1_K n (c1_0 n) g = c1_K n c s, w (g * s⁻¹) :=
 open Finset in sum_bij (fun g _ => g * s) (fun _ h => mem_filter.mpr
  ⟨c1_mt.mpr (mul_mem (c1_mt.mp (c1_m1 h).1) hs), (c1_m1 h).2 ▸ rfl⟩)
  (fun _ _ _ _ => mul_right_cancel) (fun g h => ⟨g * s⁻¹, mem_filter.mpr ⟨c1_mt.mpr
   (mul_mem (c1_mt.mp (c1_m1 h).1) (inv_mem hs)), funext fun u =>
    by simpa [colorStep] using congrFun (c1_m1 h).2 (s⁻¹ u)⟩, by simp⟩) fun _ _ => by simp
private lemma color_pullback_sum (n : ℕ) (φ : (Sticker n → Fin 6) → ℝ) : (Nat.card (RubikGroup n) :
 ℝ)⁻¹ * (∑ᶠ g : RubikGroup n, φ (colorStep n (solvedColoring n) g.1)) = (Nat.card (ColorConfigs n) :
 ℝ)⁻¹ * ∑ᶠ c : ColorConfigs n, φ c.1 := by
 open Finset in
 cases c1_nf (c1_R n : Set (c1_P n));cases c1_nf (c1_C n);cases c1_nd (Sticker n → Fin 6)
 let G:=(c1_R n : Set (c1_P n)).toFinset;let p:=c1_K n (c1_0 n)
 rw [c1_fg (c1_R n) (φ <| p ·),c1_fs (c1_C n) φ, c1_ns (c1_R n),c1_nc (c1_C n)]
 refine c1_bi G (c1_C n).toFinset p (fun g h => c1_mt.mpr ⟨g,c1_mt.mp h,rfl⟩)
  (sum_pos (s:=G.filter (p · = c1_0 n)) (fun _ _ => zero_lt_one)
   ⟨1,mem_filter.mpr ⟨c1_mt.mpr (one_mem _),
   funext fun _ => rfl⟩⟩).ne' (fun _ h => ?_) φ
 rcases c1_mt.mp h with ⟨_,g,rfl⟩;exact (c1_cb (c1_0 n) g fun _ => 1).symm
private lemma schreier_transfers (n : ℕ) (S : Set (Equiv.Perm (Sticker n))) (hC : 2 ≤ Nat.card
 (ColorConfigs n)) (hS : 0 < Nat.card S) (hSG : S ⊆ (RubikGroup n : Set (Equiv.Perm (Sticker n)))) :
 cayleySpectralGap n (RubikGroup n) S ≤ colorSpectralGap n S ∧ cayleyMinEigenvalue n (RubikGroup n)
 S ≤ colorMinEigenvalue n S ∧ cayleyLogSobolev n (RubikGroup n) S ≤ colorLogSobolev n S ∧ (∀ t : ℕ,
 colorTVDist n S t ≤ cayleyTVDist n (RubikGroup n) S t) := by
 open Finset in
 cases c1_nf (c1_R n : Set (c1_P n));cases c1_nf (c1_C n);cases c1_nf S
 classical
 let p:=c1_K n (c1_0 n);let B:=color_pullback_sum n
 let R:=(c1_R n : Set (c1_P n)).toFinset;let C:=(c1_C n).toFinset
 have m0 : c1_0 n ∈ c1_C n:=⟨1,one_mem _,rfl⟩
 have sm (F) : cayleySecondMoment n (c1_R n) (F ∘ p)=colorSecondMoment n F:=B (F · ^ 2)
 have dr (F) : cayleyDirichlet n (c1_R n) S (F ∘ p)=colorDirichlet n S F:=by
  rw [cayleyDirichlet,colorDirichlet,c1_ff (α := S),c1_ff (α := S),mul_inv,mul_assoc,mul_sum]
  conv_rhs => rw [mul_inv,mul_assoc,mul_sum]
  exact congrArg _ (c1_sr fun s _ => B fun c => (F c - F (c1_K n c s.1)) ^ 2)
 have en (F) : cayleyEntropy n (c1_R n) (F ∘ p)=colorEntropy n F:=by
  unfold cayleyEntropy colorEntropy;rw [sm F];exact B fun c => F c ^ 2*Real.log (F c ^ 2 / _)
 have ne {F : _ → ℝ} : (∃ c : c1_C n,F c.1 ≠ 0) → ∃ g : c1_R n,(F ∘ p) g.1 ≠ 0 :=
  fun ⟨⟨_,g,h,rfl⟩,e⟩ => ⟨⟨g,h⟩,e⟩
 refine ⟨?_, ?_, ?_,fun t => ?_⟩
 · obtain ⟨G,h0,c,m,e⟩:=exists_zero_mean_ne_zero C (by rwa [← c1_nc])
   refine le_csInf ⟨_,G,by rwa [c1_fs],⟨⟨c,c1_mt.mp m⟩,e⟩,rfl⟩ ?_
   rintro _ ⟨F,f0,fn,rfl⟩;exact csInf_le (c1_gb _ S) ⟨F ∘ p,(mul_eq_zero.mp ((B F).trans
    (by simp [f0]))).resolve_left (inv_ne_zero (c1_sp (c1_R n)).2.ne'),ne fn,by rw [dr,sm]⟩
 · refine le_csInf ⟨_,fun _ => 1,⟨⟨_,m0⟩,one_ne_zero⟩,rfl⟩ fun _ ⟨F,fn,e⟩ => e ▸
    csInf_le (c1_mb _ S hS hSG) ⟨F ∘ p,ne fn, ?_⟩
   rw [sm];congr 1;symm;refine (B fun c => F c*((Nat.card S : ℝ)⁻¹ * ∑ᶠ s : S,
    F (c1_K n c s.1))).trans ?_;rw [mul_inv,mul_assoc];congr 1
   simp_rw [c1_ff,mul_left_comm (F _), ← mul_sum]
 · let G (c) : ℝ := if c=c1_0 n then 1 else 0
   refine le_csInf ⟨_,G, ?_,rfl⟩ fun _ ⟨F,fe,e⟩ => e ▸ csInf_le ⟨0,fun _ ⟨f,q,e'⟩ =>
    e' ▸ div_nonneg (c1_dn _ S f) q.le⟩ ⟨F ∘ p,by rwa [en],by rw [dr,en]⟩
   set u:=(Nat.card (c1_C n) : ℝ)⁻¹; rw [colorEntropy,show colorSecondMoment n G=u by
    rw [colorSecondMoment,c1_fs (c1_C n) (G · ^ 2)];simp [G,ite_pow,m0];rfl,
    c1_fs (c1_C n) fun c => G c ^ 2*Real.log (G c ^ 2 / u)]
   simp only [G,u,ite_pow,one_pow,zero_pow two_ne_zero,ite_mul,one_mul,zero_mul,
    sum_ite_eq', c1_mt.mpr m0, ↓reduceIte,div_inv_eq_mul]
   exact mul_pos (inv_pos.mpr (c1_cp (by omega))) (Real.log_pos (Nat.one_lt_cast.mpr hC))
 · let U:=colorWalkLaw n S;let W:=cayleyWalkLaw n S
   have lw (m) : ∀ c ∈ C,U m c = ∑ g ∈ R.filter (p · = c),W m g:=by
    induction m with
    | zero =>
     intro c _;simp only [U,W,colorWalkLaw,cayleyWalkLaw,sum_ite_eq', mem_filter]
     rcases eq_or_ne c (c1_0 n) with rfl | h
     · exact (if_pos rfl).trans (if_pos ⟨c1_mt.mpr (one_mem _),rfl⟩).symm
     · exact (if_neg h).trans (if_neg fun q => h q.2.symm).symm
    | succ m ih =>
     intro c hc;dsimp only [U,W]
     rw [colorWalkLaw,c1_fs S (colorWalkLaw n S m <| colorStep n c ·⁻¹)]
     simp_rw [cayleyWalkLaw,fun g => c1_fs S (cayleyWalkLaw n S m <| g * ·⁻¹)]
     rw [← mul_sum,sum_comm];congr 1;refine c1_sr fun s hs => ?_
     have z:=inv_mem (hSG (c1_mt.mp hs));rcases c1_mt.mp hc with ⟨g,y,rfl⟩
     refine (ih _ (c1_mt.mpr ⟨_,mul_mem y z,rfl⟩)).trans ?_
     exact (sum_congr (ext fun _ => by simp only [mem_filter];rfl) fun _ _ => by simp).trans
      ((c1_cb (p g) z (W m <| · * s⁻¹)).symm.trans
       (sum_congr (ext fun _ => by simp only [mem_filter];rfl) fun _ _ => rfl))
   rw [colorTVDist,cayleyTVDist,c1_fs (c1_C n) (|U t · - _|),c1_fg (c1_R n) (|W t · - _|)]
   refine c1_ml ((sum_le_sum fun c hc => ?_).trans_eq (sum_fiberwise_of_maps_to
    (g:=p) (t:=C) (fun g h => c1_mt.mpr ⟨g,c1_mt.mp h,rfl⟩) _)) (by positivity)
   have hf:=B fun x => if x=c then (1 : ℝ) else 0
   rw [c1_fg (c1_R n) fun g => if p g=c then 1 else 0,
    c1_fs (c1_C n) fun x => if x=c then 1 else 0] at hf
   simp only [sum_ite_eq', show c ∈ (c1_C n).toFinset from hc, ↓reduceIte,mul_one,sum_ite,
    sum_const_zero,add_zero,c1_sc] at hf
   rw [lw t c hc, ← hf,mul_comm, ← c1_sc, ← c1_ss];exact abs_sum_le_sum_abs _ _
private lemma colorMixingTime_le_cayleyMixingTime (n : ℕ) (S : Set (Equiv.Perm (Sticker n))) (hC : 2
 ≤ Nat.card (ColorConfigs n)) (hS : 0 < Nat.card S) (hSG : S ⊆ (RubikGroup n : Set (Equiv.Perm
 (Sticker n)))) (ε : ℝ) (hex : ∃ t, cayleyTVDist n (RubikGroup n) S t ≤ ε) : colorMixingTime n S ε ≤
 cayleyMixingTime n (RubikGroup n) S ε :=
 csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩
  (((schreier_transfers n S hC hS hSG).2.2.2 _).trans (Nat.sInf_mem hex))
private lemma sliceCoord_abs_lt {n k : ℕ} (hk : k < n) : |sliceCoord n k| < (n : ℤ) := by
 rw [sliceCoord,abs_lt];omega
private lemma sliceCoord_of_abs_lt_parity {n : ℕ} {x : ℤ} (hx : |x| < (n : ℤ)) (hp : (x + (n : ℤ) -
 1) % 2 = 0) : ∃ k : Fin n, sliceCoord n k.1 = x := by
 rw [abs_lt] at hx;exact ⟨⟨((x+n - 1) / 2).toNat,by omega⟩,by simp only [sliceCoord];omega⟩
private lemma sliceCoord_eq_zero_iff {n k : ℕ} : sliceCoord n k = 0 ↔ 2 * k + 1 = n := by
 unfold sliceCoord;omega
private lemma sliceCoord_zero (n : ℕ) : sliceCoord n 0 = -(n : ℤ) + 1 :=
 by rw [sliceCoord]; omega
private def depthVal (n r : ℕ) : ℤ := (n : ℤ) - 1 - 2 * (r : ℤ)
private def depthSlice (n : ℕ) (r : Fin (n / 2)) (side : Bool) : Fin n := if side then ⟨n - 1 - r.1,
 by omega⟩ else ⟨r.1, by omega⟩
private lemma depthSlice_ne_mid (n : ℕ) (r : Fin (n / 2)) (side : Bool) : 2 * (depthSlice n r
 side).1 + 1 ≠ n := by
 have:=r.2;cases side <;> simp only [depthSlice,Bool.false_eq_true, ↓reduceIte] <;> omega
private lemma depthSlice_inj (n : ℕ) : Function.Injective (fun p : Fin (n / 2) × Bool => depthSlice
 n p.1 p.2) := by
 rintro ⟨⟨a,u⟩,s⟩ ⟨⟨b,v⟩,t⟩ h
 cases s <;> cases t <;>
  simp only [depthSlice,Bool.false_eq_true, ↓reduceIte,Fin.mk.injEq] at h
 exacts [by congr,by omega,by omega,by congr 2;omega]
private lemma depthSlice_surj {n : ℕ} (k : Fin n) (hk : 2 * k.1 + 1 ≠ n) : ∃ (r : Fin (n / 2)) (side
 : Bool), depthSlice n r side = k :=
 if h : k.1 < n / 2 then ⟨⟨k.1, h⟩, false, rfl⟩
 else ⟨⟨n - 1 - k.1, by omega⟩, true, Fin.ext (by simp only [depthSlice, ↓reduceIte]; omega)⟩
private lemma sliceCoord_depthSlice (n : ℕ) (r : Fin (n / 2)) (side : Bool) : sliceCoord n
 (depthSlice n r side).1 = if side then depthVal n r.1 else -depthVal n r.1 := by
 have:=r.2;cases side <;>
  simp only [depthSlice,sliceCoord,depthVal,Bool.false_eq_true, ↓reduceIte] <;> omega
private def isStickerPt (n : ℕ) (p : Fin 3 → ℤ) : Prop :=
 ∃ a : Fin 3, |p a| = (n : ℤ) ∧ ∀ i : Fin 3, i ≠ a → |p i| < (n : ℤ) ∧ (p i + (n : ℤ) - 1) % 2 = 0
private lemma mem_stickerFinset_iff {n : ℕ} (_ : 1 ≤ n) (p : Fin 3 → ℤ) : p ∈ stickerFinset n ↔
 isStickerPt n p := by
 refine ⟨fun hp => ?_,fun ⟨a,ha,hr⟩ => ?_⟩
 · rcases Finset.mem_image.mp hp with ⟨⟨a,s,u,v⟩,_,rfl⟩
   have pr (k) : (sliceCoord n k+(n : ℤ) - 1) % 2=0:=by rw [sliceCoord];omega
   refine ⟨a,by fin_cases a <;> cases s <;> simp [mkStickerPoint],fun i D => ?_⟩
   fin_cases a <;> fin_cases i <;> first
    | exact (D rfl).elim | exact ⟨sliceCoord_abs_lt u.2,pr _⟩
    | exact ⟨sliceCoord_abs_lt v.2,pr _⟩
 · obtain ⟨s,hs⟩ : ∃ s : Bool,p a=if s then (n : ℤ) else -n :=
    (eq_or_eq_neg_of_abs_eq ha).elim (⟨true, ·⟩) (⟨false, ·⟩)
   have d {i} (h : i ≠ a):=sliceCoord_of_abs_lt_parity (hr i h).1 (hr i h).2
   let k (i) : Fin n:=if h : i ≠ a then (d h).choose else ⟨0, ‹_›⟩
   have hk {i} (h : i ≠ a) : sliceCoord n (k i).1=p i:=by simp [k,h,(d h).choose_spec]
   exact Finset.mem_image.mpr ⟨(a,s,k (if a=0 then 1 else 0),k (if a=2 then 1 else 2)),
    Finset.mem_univ _,funext fun i => by fin_cases a <;> fin_cases i <;> simp_all [mkStickerPoint]⟩
private lemma card_sticker {n : ℕ} (hn : 1 ≤ n) : Nat.card (Sticker n) = 6 * n ^ 2 := by
 rw [Nat.card_eq_fintype_card,Fintype.card_coe,stickerFinset,
  c1_ci _ fun ⟨a,s,u,v⟩ ⟨b,t,x,y⟩ h => by
   obtain rfl : a=b:=by
    by_contra e;have:=congrArg (|· b|) h
    have : |mkStickerPoint n (a,s,u,v) b| < n:=by
     fin_cases a <;> fin_cases b <;> first
      | exact (e rfl).elim | exact sliceCoord_abs_lt u.2 | exact sliceCoord_abs_lt v.2
    have : |mkStickerPoint n (b,t,x,y) b| = n:=by
     fin_cases b <;> cases t <;> simp [mkStickerPoint]
    omega
   have h0:=congrFun h 0;have h1:=congrFun h 1;have h2:=congrFun h 2
   fin_cases a <;> cases s <;> cases t <;> simp only [mkStickerPoint,sliceCoord,
    Bool.false_eq_true, ↓reduceIte,Prod.mk.injEq,Fin.ext_iff,true_and] at h0 h1 h2 ⊢ <;>
    omega,
  Finset.card_univ];simp;ring1
private lemma signed_perm_mem_stickerFinset {n : ℕ} {p : Fin 3 → ℤ} (hp : p ∈ stickerFinset n) (π :
 Equiv.Perm (Fin 3)) (sg : Fin 3 → Bool) : (fun i => if sg i then -p (π i) else p (π i)) ∈
 stickerFinset n := by
 rcases Nat.eq_zero_or_pos n with rfl | hn
 · rcases Finset.mem_image.mp hp with ⟨⟨_,_,u,_⟩,_,_⟩;exact u.elim0
 rw [mem_stickerFinset_iff hn] at hp ⊢; rcases hp with ⟨a,ha,hr⟩
 refine ⟨π.symm a,by dsimp only;cases sg (π.symm a) <;> simp [ha],fun i D => ?_⟩
 obtain ⟨h1,h2⟩:=hr (π i) fun e => D (e ▸ π.symm_apply_apply i).symm
 dsimp only;by_cases c : sg i=true <;> simp only [c, ↓reduceIte,abs_neg] <;>
  exact ⟨h1,by omega⟩
private lemma axisRot_four (a : Fin 3) (p : Fin 3 → ℤ) : axisRot a (axisRot a (axisRot a (axisRot a
 p))) = p :=
 funext fun i => by fin_cases a <;> fin_cases i <;> simp [axisRot]
private lemma axisRot_self (a : Fin 3) (p : Fin 3 → ℤ) : axisRot a p a = p a := by fin_cases a <;>
 rfl
private lemma axisRot_mem_stickerFinset {n : ℕ} (a : Fin 3) {p : Fin 3 → ℤ} (hp : p ∈ stickerFinset
 n) : axisRot a p ∈ stickerFinset n := by
 open Equiv in
 let m:=signed_perm_mem_stickerFinset hp
 fin_cases a <;> [convert m (swap 1 2) (· == 1) using 1;convert m (swap 0 2) (· == 2) using 1;
  convert m (swap 0 1) (· == 0) using 1] <;> (ext i;fin_cases i <;> rfl)
private def axisRotPow (a : Fin 3) : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ)
 | 0, p => p | e + 1, p => axisRot a (axisRotPow a e p)
private lemma axisRotPow_add (a : Fin 3) (e₁ e₂ : ℕ) (p : Fin 3 → ℤ) :
 axisRotPow a (e₁ + e₂) p = axisRotPow a e₁ (axisRotPow a e₂ p) := by
 induction e₁ with | zero => simp [axisRotPow] | succ _ ih => simp [Nat.succ_add,axisRotPow,ih]
private lemma axisRotPow_four (a : Fin 3) (p : Fin 3 → ℤ) : axisRotPow a 4 p = p :=
 axisRot_four a p
private lemma axisRotPow_self (a : Fin 3) (e : ℕ) (p : Fin 3 → ℤ) : axisRotPow a e p a = p a := by
 induction e with | zero => rfl | succ _ ih => simp [axisRotPow,axisRot_self,ih]
private lemma axisRotPow_mem {n : ℕ} (a : Fin 3) (e : ℕ) {p : Fin 3 → ℤ} (hp : p ∈ stickerFinset n)
 : axisRotPow a e p ∈ stickerFinset n := by
 induction e with | zero => exact hp | succ _ ih => exact axisRot_mem_stickerFinset a ih
private lemma inSliceLayer_of_coord_eq {n : ℕ} (a : Fin 3) (k : Fin n) {p q : Fin 3 → ℤ} (h : p a =
 q a) : inSliceLayer n a k p = inSliceLayer n a k q := by simp [inSliceLayer, h]
private lemma inSliceLayer_disjoint (n : ℕ) (a : Fin 3) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) (p : Fin 3 →
 ℤ) (h1 : inSliceLayer n a k₁ p = true) : inSliceLayer n a k₂ p = false := by
 have:=k₁.2;have:=k₂.2;have:=Fin.val_ne_of_ne hne;refine Bool.eq_false_iff.mpr fun h2 => ?_
 simp only [inSliceLayer,sliceCoord,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h1 h2
 rcases h1 with (_ | _) | _ <;> rcases h2 with (_ | _) | _ <;> omega
private lemma inWideBlock_of_coord_eq {n : ℕ} (a : Fin 3) (side : Bool) (w : ℕ) {p q : Fin 3 → ℤ} (h
 : p a = q a) : inWideBlock n a side w p = inWideBlock n a side w q := by
 simp only [inWideBlock,inSliceLayer_of_coord_eq a _ h]
private def condAxisPerm (n : ℕ) (a : Fin 3) (cond : (Fin 3 → ℤ) → Bool)
  (hinv : ∀ p, cond (axisRot a p) = cond p) : Equiv.Perm (Sticker n) where
 toFun s := ⟨if cond s.1 then axisRot a s.1 else s.1, by
  split_ifs; exacts [axisRot_mem_stickerFinset a s.2, s.2]⟩
 invFun s := ⟨if cond s.1 then axisRotPow a 3 s.1 else s.1, by
  split_ifs; exacts [axisRotPow_mem a 3 s.2, s.2]⟩
 left_inv s := by
  ext1; dsimp only
  by_cases hc : cond s.1 = true
  · simp [hc, hinv s.1, axisRotPow, axisRot_four]
  · simp [hc]
 right_inv s := by
  ext1; dsimp only
  by_cases hc : cond s.1 = true
  · simp [hc, axisRotPow, hinv, axisRot_four]
  · simp [hc]
private lemma condAxisPerm_pow_val (n : ℕ) (a : Fin 3) (cond : (Fin 3 → ℤ) → Bool) (hinv : ∀ p, cond
 (axisRot a p) = cond p) (e : ℕ) (s : Sticker n) : ((condAxisPerm n a cond hinv ^ e) s).1 = if cond
 s.1 then axisRotPow a e s.1 else s.1 := by
 have hp (m) : cond (axisRotPow a m s.1)=cond s.1:=by
  induction m with | zero => rfl | succ _ ih => simp [axisRotPow,hinv,ih]
 induction e with
 | zero => simp [axisRotPow]
 | succ e ih =>
  have h (t) : (condAxisPerm n a cond hinv t).1=if cond t.1 then axisRot a t.1 else t.1:=rfl
  rw [pow_succ', Equiv.Perm.mul_apply,h,ih]
  by_cases c : cond s.1=true <;> simp [c,hp,axisRotPow]
private lemma c1_p4 {n a c h} : condAxisPerm n a c h ^ 4 = 1 := by
 ext : 2;simp [condAxisPerm_pow_val,axisRotPow_four]
private lemma c1_iv {G} [Group G] {g : G} (h : g ^ 4 = 1) {e} (h3 : e ≤ 3) :
 (g ^ e)⁻¹ = g ^ (4 - e) :=
 mul_left_cancel (a := g ^ e) <| by rw [mul_inv_cancel, ← pow_add, show e + (4 - e) = 4 by omega, h]
private lemma condAxisPerm_comm (n : ℕ) (a : Fin 3) (c₁ c₂ : (Fin 3 → ℤ) → Bool) (h₁ : ∀ p, c₁
 (axisRot a p) = c₁ p) (h₂ : ∀ p, c₂ (axisRot a p) = c₂ p) : condAxisPerm n a c₁ h₁ * condAxisPerm n
 a c₂ h₂ = condAxisPerm n a c₂ h₂ * condAxisPerm n a c₁ h₁ := by
 ext s : 2;open Equiv in simp only [Perm.mul_apply,condAxisPerm,coe_fn_mk]
 by_cases p : c₁ s.1=true <;> by_cases q : c₂ s.1=true <;> simp [p,q,h₁, h₂]
private def sliceTurn (n : ℕ) (a : Fin 3) (k : Fin n) : Equiv.Perm (Sticker n) := condAxisPerm n a
 (inSliceLayer n a k) (fun p => inSliceLayer_of_coord_eq a k (axisRot_self a p))
private lemma isSliceTurn_sliceTurn (n : ℕ) (a : Fin 3) (k : Fin n) : IsSliceTurn n a k (sliceTurn n
 a k) := fun _ => rfl
private lemma isSliceTurn_eq {n : ℕ} {a : Fin 3} {k : Fin n} {g : Equiv.Perm (Sticker n)} (hg :
 IsSliceTurn n a k g) : g = sliceTurn n a k := by ext s : 2; exact hg s
private lemma sliceTurn_pow_val (n : ℕ) (a : Fin 3) (k : Fin n) (e : ℕ) (s : Sticker n) :
 ((sliceTurn n a k ^ e) s).1 = if inSliceLayer n a k s.1 then axisRotPow a e s.1 else s.1 :=
 condAxisPerm_pow_val n a _ _ e s
private lemma sliceTurn_pow_four (n : ℕ) (a : Fin 3) (k : Fin n) : sliceTurn n a k ^ 4 = 1 :=
 c1_p4
private lemma sliceTurn_pow_inv (n : ℕ) (a : Fin 3) (k : Fin n) {e : ℕ} (h1 : 1 ≤ e) (h3 : e ≤ 3) :
 (sliceTurn n a k ^ e)⁻¹ = sliceTurn n a k ^ (4 - e) :=
 have _ := h1; c1_iv c1_p4 h3
private def wideTurn (n : ℕ) (a : Fin 3) (side : Bool) (w : ℕ) : Equiv.Perm (Sticker n) :=
 condAxisPerm n a (inWideBlock n a side w) (fun p => inWideBlock_of_coord_eq a side w (axisRot_self
 a p))
private lemma isWideTurn_wideTurn (n : ℕ) (a : Fin 3) (side : Bool) (w : ℕ) : IsWideTurn n a side w
 (wideTurn n a side w) := fun _ => rfl
private lemma isWideTurn_eq {n : ℕ} {a : Fin 3} {side : Bool} {w : ℕ} {g : Equiv.Perm (Sticker n)}
 (hg : IsWideTurn n a side w g) : g = wideTurn n a side w := by ext s : 2; exact hg s
private lemma wideTurn_pow_val (n : ℕ) (a : Fin 3) (side : Bool) (w e : ℕ) (s : Sticker n) :
 ((wideTurn n a side w ^ e) s).1 = if inWideBlock n a side w s.1 then axisRotPow a e s.1 else s.1 :=
 condAxisPerm_pow_val n a _ _ e s
private lemma wideTurn_pow_four (n : ℕ) (a : Fin 3) (side : Bool) (w : ℕ) : wideTurn n a side w ^ 4
 = 1 := c1_p4
private lemma wideTurn_pow_inv (n : ℕ) (a : Fin 3) (side : Bool) (w : ℕ) {e : ℕ} (h1 : 1 ≤ e) (h3 :
 e ≤ 3) : (wideTurn n a side w ^ e)⁻¹ = wideTurn n a side w ^ (4 - e) :=
 have _ := h1; c1_iv c1_p4 h3
private lemma inWideBlock_iff (n : ℕ) (a : Fin 3) (side : Bool) (w : ℕ) (p : Fin 3 → ℤ) :
 inWideBlock n a side w p = true ↔ ∃ k : Fin n, (if side then n ≤ k.1 + w else k.1 + 1 ≤ w) ∧
 inSliceLayer n a k p = true := by
 cases side <;> simp [inWideBlock,Nat.ble_eq]
private lemma wideTurn_zero (n : ℕ) (a : Fin 3) (side : Bool) : wideTurn n a side 0 = 1 := by
 ext s : 2;refine if_neg fun h => ?_;rcases (inWideBlock_iff n a side 0 s.1).mp h with ⟨k,hk,_⟩
 have:=k.2;cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk <;> omega
private def c2_a (k) := (List.finRange k).all
private lemma c2_b {k p} : c2_a k p = true ↔ ∀ i, p i = true := by simp [c2_a]
private lemma c2_2 {j k} {p : Fin j → Fin k → Bool} (h : (c2_a j fun a => c2_a k (p a)) = true)
 (a b) : p a b = true := c2_b.1 (c2_b.1 h a) b
private def c2_e (k) := (List.finRange k).any
private lemma c2_v {k p} : c2_e k p = true ↔ ∃ i, p i = true := by simp [c2_e]
private lemma c2_g {a b} (h : (a && b) = true) : a = true ∧ b = true := Bool.and_eq_true_iff.1 h
private lemma c2_y {p} (h : [false, true].all p = true) (b) : p b = true := by cases b <;> simp_all
private lemma wideTurn_succ {n : ℕ} (a : Fin 3) (side : Bool) (r : Fin (n / 2)) : wideTurn n a side
 (r.1 + 1) = wideTurn n a side r.1 * sliceTurn n a (depthSlice n r side) := by
 have:=r.2;set d:=depthSlice n r side;ext s : 2;dsimp [wideTurn,sliceTurn,condAxisPerm]
 rw [show inWideBlock n a side (r.1+1) s.1=(inWideBlock n a side r.1 s.1 ||
  inSliceLayer n a d s.1) from Bool.eq_iff_iff.2 (by simp only [inWideBlock_iff,show ∀ k : Fin n,
   (if side then n ≤ k.1+(r.1+1) else k.1+1 ≤ r.1+1) ↔ (if side then n ≤ k.1+r.1 else
    k.1+1 ≤ r.1) ∨ k=d from fun _ => by cases side <;> simp [d,depthSlice,Fin.ext_iff] <;>
    omega,Bool.or_eq_true,or_and_right,exists_or,exists_eq_left])]
 by_cases l : inSliceLayer n a d s.1=true
 · simp only [l,Bool.or_true,ite_true,inWideBlock_of_coord_eq a side r.1 (axisRot_self a s.1)]
   exact (if_neg fun h => let ⟨k,u,p⟩:=(inWideBlock_iff ..).1 h;Bool.false_ne_true
    ((inSliceLayer_disjoint n a (by rintro rfl;cases side <;> simp [d,depthSlice] at u;omega)
     s.1 p).symm.trans l)).symm
 · simp [l]
private lemma wideTurn_one (n : ℕ) (a : Fin 3) (side : Bool) (hd : 0 < n / 2) : wideTurn n a side 1
 = sliceTurn n a (depthSlice n ⟨0, hd⟩ side) := by
 simpa [wideTurn_zero] using wideTurn_succ a side ⟨0,hd⟩
private lemma sliceTurn_eq_wideTurn_mul_inv (n : ℕ) (a : Fin 3) (side : Bool) (r : Fin (n / 2)) :
 sliceTurn n a (depthSlice n r side) = wideTurn n a side (r.1 + 1) * (wideTurn n a side r.1)⁻¹ := by
 rw [wideTurn_succ];exact eq_mul_inv_of_mul_eq (condAxisPerm_comm ..)
private def c2_h {n} (h : 2 ≤ n) (a : Fin 3) (k : Fin n) : Sticker n :=
 let z := ⟨0, by omega⟩
 ⟨mkStickerPoint n (match a with | 0 => (1, true, k, z) | 1 => (2, true, z, k) | 2 => (0, true, z,
  k)), Finset.mem_image_of_mem _ (by simp)⟩
private lemma c2_B {n} (h : 2 ≤ n) (a k) : inSliceLayer n a k (c2_h h a k).1 := by
 fin_cases a <;> simp [inSliceLayer,c2_h,mkStickerPoint]
private lemma c2_A {n} (A : 2 ≤ n) {a k u v} (hu : u ≤ 3) (hv : v ≤ 3)
 (h : axisRotPow a u (c2_h A a k).1 = axisRotPow a v (c2_h A a k).1) : u = v := by
 have:=sliceCoord_zero n;have:=congrFun h 0;have:=congrFun h 1;have:=congrFun h 2
 by_contra;interval_cases u <;> interval_cases v <;> fin_cases a <;>
  (dsimp [axisRotPow,axisRot,c2_h,mkStickerPoint] at *;omega)
private lemma c2_ax {n} (A : 2 ≤ n) {a b k u v} {c : Bool} (h1 : 1 ≤ u) (h3 : u ≤ 3) (h : axisRotPow
 a u (c2_h A a k).1 = if c then axisRotPow b v (c2_h A a k).1 else (c2_h A a k).1) : a = b := by
 by_contra e;have q : axisRotPow a u (c2_h A a k).1 b=(c2_h A a k).1 b:=by
  cases c <;> simpa [axisRotPow_self] using congrFun h b
 have:=sliceCoord_zero n
 interval_cases u <;> fin_cases a <;> fin_cases b <;>
  (dsimp [axisRotPow,axisRot,c2_h,mkStickerPoint] at q;first | contradiction | omega)
private lemma sliceTurn_param_inj {n : ℕ} (hn : 2 ≤ n) {a₁ a₂ : Fin 3} {k₁ k₂ : Fin n} {e₁ e₂ : ℕ}
 (h1a : 1 ≤ e₁) (h1b : e₁ ≤ 3) (_ : 1 ≤ e₂) (h2b : e₂ ≤ 3) (heq : sliceTurn n a₁ k₁ ^ e₁ = sliceTurn
 n a₂ k₂ ^ e₂) : a₁ = a₂ ∧ k₁ = k₂ ∧ e₁ = e₂ := by
 have s:=congrArg (Subtype.val <| · (c2_h hn a₁ k₁)) heq
 simp only [sliceTurn_pow_val,c2_B,ite_true] at s;obtain rfl:=c2_ax hn h1a h1b s
 obtain rfl : k₁ = k₂ := by
  by_contra h;rw [inSliceLayer_disjoint n a₁ h _ (c2_B hn a₁ k₁)] at s
  cases c2_A hn h1b (Nat.zero_le 3) s;omega
 exact ⟨rfl,rfl,c2_A hn h1b h2b (by simpa [c2_B] using s)⟩
private lemma wideTurn_param_inj {n : ℕ} (hn : 2 ≤ n) {a₁ a₂ : Fin 3} {s₁ s₂ : Bool} {w₁ w₂ e₁ e₂ :
 ℕ} (hw1a : 1 ≤ w₁) (hw1b : w₁ ≤ n / 2) (hw2a : 1 ≤ w₂) (hw2b : w₂ ≤ n / 2) (he1a : 1 ≤ e₁) (he1b :
 e₁ ≤ 3) (he2a : 1 ≤ e₂) (he2b : e₂ ≤ 3) (heq : wideTurn n a₁ s₁ w₁ ^ e₁ = wideTurn n a₂ s₂ w₂ ^ e₂)
 : a₁ = a₂ ∧ s₁ = s₂ ∧ w₁ = w₂ ∧ e₁ = e₂ := by
 have A (s w) (k : Fin n) : inWideBlock n a₁ s w (c2_h hn a₁ k).1 ↔
  if s then n ≤ k.1+w else k.1+1 ≤ w:=by
  simp only [inWideBlock_iff];exact ⟨fun ⟨j,p,l⟩ => (by
   by_contra e;cases (inSliceLayer_disjoint n a₁ e _ l).symm.trans (c2_B hn a₁ k) : j=k) ▸ p,
   fun h => ⟨k,h,c2_B hn a₁ k⟩⟩
 have D j:=congrArg (Subtype.val <| · (c2_h hn a₁ j)) heq;simp only [wideTurn_pow_val] at D
 let k : Fin n:=⟨if s₁ then n - 1 else 0,by split_ifs <;> omega⟩
 have E:=(A s₁ w₁ k).2 (by cases s₁ <;> simp [k] <;> omega)
 have B:=D k;rw [if_pos E] at B;obtain rfl:=c2_ax hn he1a he1b B
 have C (j : Fin n) : (if s₁ then n ≤ j.1+w₁ else j.1+1 ≤ w₁) ↔
  if s₂ then n ≤ j.1+w₂ else j.1+1 ≤ w₂ := by
  rw [← A,← A];have q:=D j;cases u : inWideBlock n a₁ s₁ w₁ (c2_h hn a₁ j).1 <;>
   cases v : inWideBlock n a₁ s₂ w₂ (c2_h hn a₁ j).1 <;>
   simp only [u,v,Bool.false_eq_true,if_true,if_false] at q ⊢
  exacts [by cases c2_A hn he2b (Nat.zero_le 3) q.symm;omega,
   by cases c2_A hn he1b (Nat.zero_le 3) q;omega]
 obtain rfl : s₁ = s₂ := by have:=C ⟨0,by omega⟩;cases s₁ <;> cases s₂ <;> simp_all <;> omega
 obtain rfl : w₁ = w₂ := by
  have:=C ⟨if s₁ then n - 1 - min w₁ w₂ else min w₁ w₂,by split_ifs <;> omega⟩
  cases s₁ <;> simp at this <;> omega
 exact ⟨rfl,rfl,rfl,c2_A hn he1b he2b (by simpa [E] using B)⟩
private def c2_k (q : Bool) (b : Fin (cond q 2 3)) := cond q (2 * b.1 + 1) (b.1 + 1)
private def c2_f {n} {A} (t : A → Equiv.Perm (Sticker n)) (q) :=
 Set.range fun p : Fin (cond q 2 3) × A => t p.2 ^ c2_k q p.1
private lemma c2_M {n} {A} (t : A → Equiv.Perm (Sticker n)) :
 Subgroup.closure (c2_f t true) = Subgroup.closure (c2_f t false) := le_antisymm
  (Subgroup.closure_mono fun _ ⟨⟨b,x⟩,p⟩ => ⟨(⟨2*b.1,by have h:=b.2;simp at h ⊢ <;> omega⟩,x),p⟩)
  ((Subgroup.closure_le _).2 fun _ ⟨⟨b, x⟩, p⟩ => by
   rw [← p]; exact Subgroup.pow_mem (Subgroup.closure (c2_f t true))
    (Subgroup.subset_closure ⟨(⟨0, by simp⟩, x), pow_one _⟩) (c2_k false b))
private lemma c2_em (q : Bool) {e} :
 (if q then e = 1 ∨ e = 3 else 1 ≤ e ∧ e ≤ 3) ↔ ∃ b, c2_k q b = e :=
 ⟨fun h => by cases q <;> [refine ⟨⟨e - 1, ?_⟩, ?_⟩; refine ⟨⟨e / 2, ?_⟩, ?_⟩] <;>
  (simp [c2_k] at h ⊢ <;> omega),
  fun ⟨b, h⟩ => by cases q <;> (have hb := b.2; simp [c2_k] at hb h ⊢ <;> omega)⟩
private lemma c2_L {n a k g} : IsSliceTurn n a k g ↔ g = sliceTurn n a k :=
 ⟨isSliceTurn_eq, (· ▸ isSliceTurn_sliceTurn _ _ _)⟩
private def c2_s (n) (x : _ × _ × _) := sliceTurn n x.1 (depthSlice n x.2.1 x.2.2)
private def c2_I (n) (x : _ × _ × Fin (n / 2)) := wideTurn n x.1 x.2.1 (x.2.2.1 + 1)
private def c2_D (n) (x : _ × _) := sliceTurn n x.1 x.2
private lemma c2_Y {n} {A} {t : A → Equiv.Perm (Sticker n)} {P : _ → ℕ → Prop} {S T}
 (h : ∀ g e, P g e ↔ ∃ x, t x ^ e = g) (u : ∀ g, g ∈ S ↔ ∃ e, (1 ≤ e ∧ e ≤ 3) ∧ P g e)
 (v : ∀ g, g ∈ T ↔ ∃ e, (e = 1 ∨ e = 3) ∧ P g e) : S = c2_f t false ∧ T = c2_f t true := by
 have m q g : (∃ e,(if q then e=1 ∨ e=3 else 1 ≤ e ∧ e ≤ 3) ∧ P g e) ↔ g ∈ c2_f t q:=by
  simp [c2_f,c2_em,h]
 exact ⟨Set.ext fun g => (u g).trans (m false g),Set.ext fun g => (v g).trans (m true g)⟩
private lemma c2_u (n) :
 singmasterGens n = c2_f (c2_s n) false ∧ sliceQuarterGens n = c2_f (c2_s n) true :=
 c2_Y (P := fun g e => ∃ (a : _) (k : Fin n), 2 * k.1 + 1 ≠ n ∧ g = sliceTurn n a k ^ e)
  (fun _ _ => ⟨fun ⟨a, k, u, h⟩ => let ⟨r, d, q⟩ := depthSlice_surj k u; ⟨(a, r, d), by simp
   [c2_s, q, h]⟩, fun ⟨⟨a, r, d⟩, h⟩ => ⟨a, _, depthSlice_ne_mid n r d, h.symm⟩⟩)
  (fun _ => by simp [singmasterGens, c2_L]; aesop)
  (fun _ => by simp [sliceQuarterGens, c2_L]; aesop)
private lemma c2_N (n) :
 wideGens n = c2_f (c2_I n) false ∧ wideQuarterGens n = c2_f (c2_I n) true :=
 c2_Y (P := fun g e => ∃ a d w, 1 ≤ w ∧ w ≤ n / 2 ∧ g = wideTurn n a d w ^ e)
  (fun _ _ => ⟨fun ⟨a, d, w, u, _, h⟩ => ⟨(a, d, ⟨w - 1, by omega⟩), by simp [c2_I,
  Nat.sub_add_cancel u, h]⟩,
   fun ⟨⟨a, d, r⟩, h⟩ => ⟨a, d, _, by omega, by omega, h.symm⟩⟩)
  (fun _ => ⟨fun ⟨a, d, w, e, _, x, y, u, v, p, h⟩ => ⟨e, ⟨u, v⟩, a, d, w, x, y, isWideTurn_eq p ▸
  h⟩,
   fun ⟨e, ⟨u, v⟩, a, d, w, x, y, h⟩ => ⟨a, d, w, e, _, x, y, u, v, isWideTurn_wideTurn n a d w,
   h⟩⟩)
  (fun _ => ⟨fun ⟨a, d, w, e, _, x, y, u, p, h⟩ => ⟨e, u, a, d, w, x, y, isWideTurn_eq p ▸ h⟩,
   fun ⟨e, u, a, d, w, x, y, h⟩ => ⟨a, d, w, e, _, x, y, u, isWideTurn_wideTurn n a d w, h⟩⟩)
private lemma c2_Z (n) :
 allSliceGens n = c2_f (c2_D n) false ∧ allSliceQuarterGens n = c2_f (c2_D n) true :=
 c2_Y (P := fun g e => ∃ a k, g = sliceTurn n a k ^ e)
  (fun _ _ => by simp [c2_D, Prod.exists, eq_comm])
  (fun _ => by simp [allSliceGens, c2_L]; aesop)
  (fun _ => by simp [allSliceQuarterGens, c2_L]; aesop)
private lemma c2_X {n} {A} [Fintype A] {t : A → Equiv.Perm (Sticker n)} (h4 : ∀ x, t x ^ 4 =
 1) (C : ∀ x y a b, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → t x ^ a = t y ^ b → x = y ∧ a = b) (q) {c} (D :
 cond q 2 3 * Fintype.card A = c) : 1 ∉ c2_f t q ∧ (∀ g ∈ c2_f t q, g⁻¹ ∈ c2_f t q) ∧ Nat.card (c2_f
 t q) = c := by
 have B b : 1 ≤ c2_k q b ∧ c2_k q b ≤ 3:=by
  cases q <;> (have hb:=b.2;simp [c2_k] at hb ⊢ <;> omega)
 refine ⟨fun ⟨⟨b,x⟩,p⟩ => ?_,?_,?_⟩
 · dsimp at p;rcases B b with ⟨_,_⟩;generalize c2_k q b=e at *
   cases (C x x 3 1 (by simp) le_rfl le_rfl (by simp) (by interval_cases e <;>
    [simp_all;rw [pow_succ,p,one_mul,pow_one];rw [p,pow_one,← h4 x,pow_succ',p,mul_one]])).2
 · rintro _ ⟨⟨b,x⟩,rfl⟩;exact ⟨(⟨cond q 1 2-b.1,by cases q <;> (have h:=b.2;simp at h ⊢ <;> omega)⟩,
    x),(inv_eq_of_mul_eq_one_right (by rw [← pow_add,show c2_k q b+_=4 by
     cases q <;> (have h:=b.2;simp [c2_k] at h ⊢ <;> omega),h4])).symm⟩
 · rw [c2_f,Nat.card_range_of_injective fun u v h =>
    let ⟨e,w⟩:=C _ _ _ _ (B u.1).1 (B u.1).2 (B v.1).1 (B v.1).2 h
    Prod.ext (Fin.ext (by cases q <;> (simp [c2_k] at w <;> omega)))
     e,← D];simp
private lemma gen_set_irrefl_symm_card {n : ℕ} (hn : 2 ≤ n) : ((1 : Equiv.Perm (Sticker n)) ∉
 singmasterGens n ∧ (∀ g ∈ singmasterGens n, g⁻¹ ∈ singmasterGens n) ∧ Nat.card (singmasterGens n) =
 18 * (n / 2)) ∧ ((1 : Equiv.Perm (Sticker n)) ∉ sliceQuarterGens n ∧ (∀ g ∈ sliceQuarterGens n, g⁻¹
 ∈ sliceQuarterGens n) ∧ Nat.card (sliceQuarterGens n) = 12 * (n / 2)) ∧ ((1 : Equiv.Perm (Sticker
 n)) ∉ wideGens n ∧ (∀ g ∈ wideGens n, g⁻¹ ∈ wideGens n) ∧ Nat.card (wideGens n) = 18 * (n / 2)) ∧
 ((1 : Equiv.Perm (Sticker n)) ∉ wideQuarterGens n ∧ (∀ g ∈ wideQuarterGens n, g⁻¹ ∈ wideQuarterGens
 n) ∧ Nat.card (wideQuarterGens n) = 12 * (n / 2)) ∧ ((1 : Equiv.Perm (Sticker n)) ∉ allSliceGens n
 ∧ (∀ g ∈ allSliceGens n, g⁻¹ ∈ allSliceGens n) ∧ Nat.card (allSliceGens n) = 9 * n) ∧ ((1 :
 Equiv.Perm (Sticker n)) ∉ allSliceQuarterGens n ∧ (∀ g ∈ allSliceQuarterGens n, g⁻¹ ∈
 allSliceQuarterGens n) ∧ Nat.card (allSliceQuarterGens n) = 6 * n) := by
 have C:=c2_X (t:=c2_s n) (fun _ => sliceTurn_pow_four ..) fun _ _ _ _ a b u v h =>
  let ⟨p,q,r⟩:=sliceTurn_param_inj hn a b u v h;⟨Prod.ext p (depthSlice_inj n q),r⟩
 have B:=c2_X (t:=c2_I n) (fun _ => wideTurn_pow_four ..) fun _ _ _ _ a b u v h =>
  let ⟨p,q,_,r⟩:=wideTurn_param_inj hn (by omega) (by omega) (by omega) (by omega) a b u v h
  ⟨Prod.ext p (Prod.ext q (Fin.ext (by omega))),r⟩
 have A:=c2_X (t:=c2_D n) (fun _ => sliceTurn_pow_four ..) fun _ _ _ _ a b u v h =>
  let ⟨p,q,r⟩:=sliceTurn_param_inj hn a b u v h;⟨Prod.ext p q,r⟩
 simp only [c2_u,c2_N,c2_Z]
 refine ⟨C _ ?_,C _ ?_,B _ ?_,B _ ?_,A _ ?_,A _ ?_⟩ <;> (simp;ring)
private lemma sliceQuarterGens_sub_singmaster (n : ℕ) : sliceQuarterGens n ⊆ singmasterGens n :=
 fun _ ⟨a, k, e, s, u, _, h⟩ => ⟨a, k, e, s, u, by omega, by omega, h⟩
private lemma wideQuarterGens_sub_wide (n : ℕ) : wideQuarterGens n ⊆ wideGens n :=
 fun _ ⟨a, d, w, e, s, u, v, _, h⟩ => ⟨a, d, w, e, s, u, v, by omega, by omega, h⟩
private lemma allSliceQuarterGens_sub_allSlice (n : ℕ) : allSliceQuarterGens n ⊆ allSliceGens n :=
 fun _ ⟨a, k, e, s, _, h⟩ => ⟨a, k, e, s, by omega, by omega, h⟩
private lemma singmasterGens_sub_allSlice (n : ℕ) : singmasterGens n ⊆ allSliceGens n :=
 fun _ ⟨a, k, e, s, _, h⟩ => ⟨a, k, e, s, h⟩
private lemma sliceQuarterGens_sub_allSliceQuarter (n : ℕ) : sliceQuarterGens n ⊆
 allSliceQuarterGens n := fun _ ⟨a, k, e, s, _, h⟩ => ⟨a, k, e, s, h⟩
private lemma even_allSlice_eq (n : ℕ) (he : Even n) : allSliceGens n = singmasterGens n ∧
 allSliceQuarterGens n = sliceQuarterGens n := by
 have m (k : Fin n) : 2*k.1+1 ≠ n:=by rcases he with ⟨_,rfl⟩;omega
 simp [allSliceGens,singmasterGens,allSliceQuarterGens,sliceQuarterGens,m]
private lemma c2_J (n) : Subgroup.closure (sliceQuarterGens n) = RubikGroup n := by
 simp [RubikGroup,c2_u,c2_M]
private lemma c2_P (n a d) : ∀ w ≤ n / 2, wideTurn n a d w ∈ RubikGroup n
 | 0, _ => (wideTurn_zero n a d).symm ▸ one_mem _
 | w + 1, h => let r : Fin (n / 2) := ⟨w, Nat.lt_of_succ_le h⟩
  (wideTurn_succ a d r).symm ▸ mul_mem (c2_P n a d w r.2.le)
   (Subgroup.subset_closure ((c2_u n).1 ▸ ⟨((0 : Fin 3), a, r, d), pow_one _⟩))
/-- Exact `6 * n ^ 2` surface-sticker count, irreflexivity, symmetry, and exact cardinalities of
all six generalized Singmaster generating sets for `n >= 2`, together with coincidence of all four
fixed-center generated groups with `RubikGroup n` and all-slice group coincidence (including
coincidence with `RubikGroup n` for all even `n`). -/
theorem singmaster_generators_and_group_coincidence (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Sticker n) = 6 * n ^ 2 ∧
    ((1 : Equiv.Perm (Sticker n)) ∉ singmasterGens n ∧
      (∀ g ∈ singmasterGens n, g⁻¹ ∈ singmasterGens n) ∧
      Nat.card (singmasterGens n) = 18 * (n / 2)) ∧
    ((1 : Equiv.Perm (Sticker n)) ∉ sliceQuarterGens n ∧
      (∀ g ∈ sliceQuarterGens n, g⁻¹ ∈ sliceQuarterGens n) ∧
      Nat.card (sliceQuarterGens n) = 12 * (n / 2)) ∧
    ((1 : Equiv.Perm (Sticker n)) ∉ wideGens n ∧
      (∀ g ∈ wideGens n, g⁻¹ ∈ wideGens n) ∧
      Nat.card (wideGens n) = 18 * (n / 2)) ∧
    ((1 : Equiv.Perm (Sticker n)) ∉ wideQuarterGens n ∧
      (∀ g ∈ wideQuarterGens n, g⁻¹ ∈ wideQuarterGens n) ∧
      Nat.card (wideQuarterGens n) = 12 * (n / 2)) ∧
    ((1 : Equiv.Perm (Sticker n)) ∉ allSliceGens n ∧
      (∀ g ∈ allSliceGens n, g⁻¹ ∈ allSliceGens n) ∧
      Nat.card (allSliceGens n) = 9 * n) ∧
    ((1 : Equiv.Perm (Sticker n)) ∉ allSliceQuarterGens n ∧
      (∀ g ∈ allSliceQuarterGens n, g⁻¹ ∈ allSliceQuarterGens n) ∧
      Nat.card (allSliceQuarterGens n) = 6 * n) ∧
    Subgroup.closure (sliceQuarterGens n) = RubikGroup n ∧
    Subgroup.closure (wideGens n) = RubikGroup n ∧
    Subgroup.closure (wideQuarterGens n) = RubikGroup n ∧
    Subgroup.closure (allSliceQuarterGens n) = AllSliceRubikGroup n ∧
    RubikGroup n ≤ AllSliceRubikGroup n ∧
    (Even n → AllSliceRubikGroup n = RubikGroup n) := by
 open Subgroup in
 rcases gen_set_irrefl_symm_card hn with ⟨u,v,w,x,y,z⟩
 have B a d : ∀ k ≤ n / 2,wideTurn n a d k ∈ closure (wideQuarterGens n)
  | 0,_ => by simp [wideTurn_zero]
  | k + 1,h => subset_closure ((c2_N n).2.symm ▸ ⟨((0 : Fin 2),a,d,⟨k,h⟩),pow_one _⟩)
 have A : closure (wideQuarterGens n) = RubikGroup n := le_antisymm
  ((closure_le _).2 ((c2_N n).2.symm ▸ fun _ ⟨⟨_,a,d,r⟩,e⟩ => e ▸ pow_mem (c2_P n a d _ r.2) _))
  (c2_J n ▸ (closure_le _).2 ((c2_u n).2.symm ▸ fun _ ⟨⟨_,a,r,d⟩,e⟩ => by
   rw [← e];dsimp [c2_s];rw [sliceTurn_eq_wideTurn_mul_inv]
   exact pow_mem (mul_mem (B a d _ r.2) (inv_mem (B a d _ r.2.le))) _))
 exact ⟨card_sticker (by omega),u,v,w,x,y,z,c2_J n,by rw [← A];simp [c2_N,c2_M],A,
  by simp [AllSliceRubikGroup,c2_Z,c2_M],closure_mono (singmasterGens_sub_allSlice n),
  fun e => congrArg Subgroup.closure (even_allSlice_eq n e).1⟩
private def so3Entry (i : Fin 24) :=
 let q := i.1 / 4; let a := i.1.testBit 1; let b := i.1.testBit 0
 let (x, y, z) : Fin 3 × Fin 3 × Fin 3 := match q with
  | 0 => (0, 1, 2) | 1 => (0, 2, 1) | 2 => (1, 0, 2) | 3 => (1, 2, 0) | 4 => (2, 0, 1) | _ => (2, 1,
  0)
 (x, y, z, a, b, xor (xor a b) (q == 1 || q == 2 || q == 5))
private def so3Inv (i : Fin 24) : Fin 24 := match i.1 with
 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 10
 | 10 => 9 | 11 => 11 | 12 => 16 | 13 => 18 | 14 => 19 | 15 => 17 | 16 => 12 | 17 => 15 | 18 => 13
 | 19 => 14 | 20 => 22 | 21 => 21 | 22 => 20 | _ => 23
private def c2_d (i : Fin 6) : Fin 24 := [5, 4, 20, 22, 10, 9][i.1]
private def c2_m (i : Fin 24) : List (Fin 6) :=
 let x := 61263165401567243017733453648799879599476131769821919943827 / 343 ^ i.1
 ([x, x / 7, x / 49].filterMap fun y => if h : y % 7 < 6 then some ⟨y % 7, h⟩ else none)
private def midCub (i : Fin 12) : ℤ × ℤ × ℤ := match i.1 with
 | 0 => (-1, -1, 0) | 1 => (-1, 0, -1) | 2 => (-1, 0, 1) | 3 => (-1, 1, 0) | 4 => (0, -1, -1)
 | 5 => (0, -1, 1) | 6 => (0, 1, -1) | 7 => (0, 1, 1) | 8 => (1, -1, 0) | 9 => (1, 0, -1)
 | 10 => (1, 0, 1) | _ => (1, 1, 0)
private def wObl : List (Fin 36) := [12, 8, 28, 9, 13, 8, 29, 9]
private def wWing : List (Fin 36) := [12, 8, 0, 9, 13, 8, 1, 9]
private def wX : List (Fin 36) := [12, 8, 16, 9, 13, 8, 17, 9]
private def wPlus : List (Fin 36) := [12, 4, 13, 5]
private def wCor3 : List (Fin 36) := [10, 3, 8, 2, 11, 3, 9, 2]
private def wCort : List (Fin 36) := [10, 3, 8, 2, 9, 3, 8, 2, 11, 3, 9, 2, 8, 3, 9, 2]
private def wMid3 : List (Fin 36) := [3, 3, 10, 2, 10, 3, 11, 3, 11, 3, 10, 3]
private def wMidf : List (Fin 36) := [10, 0, 10, 1, 5, 2, 6, 11, 1, 11, 0, 7, 3, 4]
private def oblS1 (i : Fin 24) : List (Fin 36) := match i.1 with
 | 0 => [] | 1 => [34, 3] | 2 => [35, 3] | 3 => [6, 22] | 4 => [29] | 5 => [30, 2, 2] | 6 => [28]
 | 7 => [31, 2, 2] | 8 => [16, 16, 2] | 9 => [18, 18, 3] | 10 => [2] | 11 => [3] | 12 => [28, 28]
 | 13 => [22, 22] | 14 => [] | 15 => [2, 2] | 16 => [16, 2] | 17 => [19, 3] | 18 => [17, 2]
 | 19 => [18, 3] | 20 => [23] | 21 => [20, 2, 2] | 22 => [21, 2, 2] | _ => [22]
private def oblS2 (i : Fin 24) : List (Fin 36) := match i.1 with
 | 0 => [] | 1 => [5, 13, 4] | 2 => [14, 10, 10] | 3 => [15, 10, 10] | 4 => [] | 5 => [5, 12, 12, 4]
 | 6 => [3, 28, 28, 2] | 7 => [10, 10] | 8 => [17, 10] | 9 => [19, 11] | 10 => [16, 10]
 | 11 => [18, 11] | 12 => [3, 29, 2] | 13 => [31, 10, 10] | 14 => [] | 15 => [30, 10, 10]
 | 16 => [16, 16, 10] | 17 => [11] | 18 => [10] | 19 => [26, 26, 10] | 20 => [24, 11]
 | 21 => [25, 11] | 22 => [26, 10] | _ => [27, 10]
private def wingS1 (i : Fin 24) : List (Fin 36) := match i.1 with
 | 0 => [] | 1 => [5, 12, 4] | 2 => [10, 0, 6] | 3 => [15, 6, 6] | 4 => [11, 16, 0, 6] | 5 => []
 | 6 => [14, 10, 0, 6] | 7 => [6, 6] | 8 => [0, 6] | 9 => [1, 6] | 10 => [3, 7] | 11 => [2, 7]
 | 12 => [0, 0, 6] | 13 => [6] | 14 => [22, 22, 6] | 15 => [7] | 16 => [5, 8, 4] | 17 => [18, 1, 6]
 | 18 => [16, 0, 6] | 19 => [5, 9, 4] | 20 => [22, 6] | 21 => [20, 7] | 22 => [21, 7] | _ => [23, 6]
private def wingS2 (i : Fin 24) : List (Fin 36) := match i.1 with
 | 0 => [] | 1 => [11, 0] | 2 => [10, 0] | 3 => [14, 14, 10, 0] | 4 => [11, 16, 0] | 5 => []
 | 6 => [14, 10, 0] | 7 => [15, 10, 0] | 8 => [0] | 9 => [1] | 10 => [16, 16, 0] | 11 => [10, 10, 0]
 | 12 => [0, 0] | 13 => [] | 14 => [22, 22] | 15 => [20, 20, 0, 0] | 16 => [17, 0] | 17 => [18, 1]
 | 18 => [16, 0] | 19 => [19, 1] | 20 => [22] | 21 => [21, 0, 0] | 22 => [20, 0, 0] | _ => [23]
private def xS1 (i : Fin 24) : List (Fin 36) := match i.1 with
 | 0 => [] | 1 => [22, 3] | 2 => [23, 3] | 3 => [14, 16] | 4 => [17] | 5 => [18, 2, 2] | 6 => [16]
 | 7 => [19, 2, 2] | 8 => [16, 16, 2] | 9 => [18, 18, 3] | 10 => [2] | 11 => [3] | 12 => [16, 16]
 | 13 => [22, 22] | 14 => [] | 15 => [2, 2] | 16 => [16, 2] | 17 => [19, 3] | 18 => [17, 2]
 | 19 => [18, 3] | 20 => [23] | 21 => [7, 22, 3] | 22 => [14, 17, 2] | _ => [22]
private def xS2 (i : Fin 24) : List (Fin 36) := match i.1 with
 | 0 => [] | 1 => [4, 13, 5] | 2 => [14, 10, 10] | 3 => [15, 10, 10] | 4 => [] | 5 => [4, 12, 12, 5]
 | 6 => [2, 16, 16, 3] | 7 => [10, 10] | 8 => [2, 17, 10, 3] | 9 => [19, 11] | 10 => [2, 16, 3]
 | 11 => [18, 11] | 12 => [2, 17, 3] | 13 => [19, 10, 10] | 14 => [] | 15 => [18, 10, 10]
 | 16 => [2, 16, 16, 10, 3] | 17 => [11] | 18 => [10] | 19 => [14, 14, 10] | 20 => [4, 12, 5]
 | 21 => [4, 13, 11, 5] | 22 => [14, 10] | _ => [15, 10]
private def plusS1 (i : Fin 24) : List (Fin 36) := match i.1 with
 | 0 => [] | 1 => [5, 12, 4] | 2 => [15, 8, 8] | 3 => [14, 8, 8] | 4 => [5, 12, 12, 4] | 5 => []
 | 6 => [8, 8] | 7 => [14, 14, 8, 8] | 8 => [16, 8] | 9 => [18, 9] | 10 => [17, 8] | 11 => [19, 9]
 | 12 => [0, 16, 8] | 13 => [1, 16, 8] | 14 => [3, 17, 8] | 15 => [2, 17, 8] | 16 => [8]
 | 17 => [18, 18, 9] | 18 => [16, 16, 8] | 19 => [9] | 20 => [4, 13, 5] | 21 => [13, 7, 12]
 | 22 => [5, 13, 4] | _ => [13, 6, 12]
private def plusS2 (i : Fin 24) : List (Fin 36) := match i.1 with
 | 0 => [] | 1 => [7, 22, 22] | 2 => [13, 4, 12] | 3 => [6, 22, 22] | 4 => [13, 5, 12] | 5 => []
 | 6 => [5, 14, 4] | 7 => [5, 15, 4] | 8 => [0, 23] | 9 => [1, 23] | 10 => [2, 22] | 11 => [3, 22]
 | 12 => [0, 0, 23] | 13 => [23] | 14 => [22] | 15 => [2, 2, 22] | 16 => [16, 2, 22]
 | 17 => [19, 3, 22] | 18 => [17, 2, 22] | 19 => [18, 3, 22] | 20 => [] | 21 => [20, 2, 2, 22]
 | 22 => [13, 4, 4, 12] | _ => [22, 22]
private def corS1 (i : Fin 8) : List (Fin 36) := match i.1 with
 | 0 => [9, 2] | 1 => [11] | 2 => [9, 4, 2] | 3 => [7, 10] | 4 => [] | 5 => [] | 6 => [8, 4]
 | _ => [10]
private def corS2 (i : Fin 8) : List (Fin 36) := match i.1 with
 | 0 => [1, 6, 6] | 1 => [0, 7] | 2 => [6, 6] | 3 => [7] | 4 => [] | 5 => [] | 6 => [6] | _ => []
private def corT1 (i : Fin 8) : List (Fin 36) := match i.1 with
 | 0 => [0, 5, 2] | 1 => [5, 2] | 2 => [6, 6] | 3 => [7] | 4 => [9, 6] | 5 => [] | 6 => [6]
 | _ => []
private def midS1 (i : Fin 12) : List (Fin 36) := match i.1 with
 | 0 => [5] | 1 => [0, 5, 1] | 2 => [] | 3 => [1, 11, 0] | 4 => [4, 4] | 5 => [] | 6 => [8, 2, 4]
 | 7 => [1, 10, 10, 0] | 8 => [4] | 9 => [2, 4] | 10 => [3, 4] | _ => [2, 2, 4]
private def midS2 (i : Fin 12) : List (Fin 36) := match i.1 with
 | 0 => [10, 5, 11] | 1 => [8, 6, 3] | 2 => [] | 3 => [6, 6, 3] | 4 => [9, 2, 2] | 5 => []
 | 6 => [6, 3] | 7 => [7, 3] | 8 => [2] | 9 => [2, 2] | 10 => [] | _ => [3]
private def so3Perm (ρ : Fin 24) (i : Fin 3) : Fin 3 :=
 let (p0, p1, p2, _, _, _) := so3Entry ρ
 match i with | 0 => p0 | 1 => p1 | 2 => p2
private def so3Sign (ρ : Fin 24) (i : Fin 3) : Bool :=
 let (_, _, _, s0, s1, s2) := so3Entry ρ
 match i with | 0 => s0 | 1 => s1 | 2 => s2
private def so3Pt (ρ : Fin 24) (p : Fin 3 → ℤ) (i : Fin 3) : ℤ := if so3Sign ρ i then -p (so3Perm ρ
 i) else p (so3Perm ρ i)
private def so3Sym (ρ : Fin 24) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
 let get (i : Fin 3) : ℤ := match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
 let app (i : Fin 3) : ℤ := if so3Sign ρ i then -get (so3Perm ρ i) else get (so3Perm ρ i)
 (app 0, app 1, app 2)
private lemma so3Pt_left_inv (r p) : so3Pt (so3Inv r) (so3Pt r p) = p := by
 fin_cases r <;> ext i <;> fin_cases i <;> first | rfl | exact neg_neg _
private lemma so3Pt_right_inv (r p) : so3Pt r (so3Pt (so3Inv r) p) = p := by
 simpa [show so3Inv (so3Inv r)=r by fin_cases r <;> rfl] using so3Pt_left_inv (so3Inv r) p
private lemma so3Pt_mem {n} (r) {p} (h : p ∈ stickerFinset n) : so3Pt r p ∈ stickerFinset n :=
 signed_perm_mem_stickerFinset h ⟨_, so3Perm (so3Inv r), fun i => by fin_cases r <;> fin_cases i <;>
  rfl, fun i => by fin_cases r <;> fin_cases i <;> rfl⟩ _
private def cubeRot (n : ℕ) (ρ : Fin 24) : Equiv.Perm (Sticker n) where
 toFun s := ⟨so3Pt ρ s.1, so3Pt_mem ρ s.2⟩
 invFun s := ⟨so3Pt (so3Inv ρ) s.1, so3Pt_mem (so3Inv ρ) s.2⟩
 left_inv s := Subtype.ext (so3Pt_left_inv ρ s.1)
 right_inv s := Subtype.ext (so3Pt_right_inv ρ s.1)
private lemma cubeRot_inv (n : ℕ) (ρ : Fin 24) : (cubeRot n ρ)⁻¹ = cubeRot n (so3Inv ρ) := by
 ext1;rfl
private def c2_l (a b) := let q := so3Sym a (so3Sym b (1, 2, 3))
 ((List.finRange 24).find? (so3Sym · (1, 2, 3) == q)).getD 0
private lemma c2_9 (a b p) : so3Pt a (so3Pt b p) = so3Pt (c2_l a b) p := by
 ext i;have k:=c2_b.1 (c2_2 (p:=fun a b => c2_a 3 fun i => let j:=so3Perm a i
  so3Perm (c2_l a b) i == so3Perm b j && so3Sign (c2_l a b) i == xor (so3Sign a i) (so3Sign b j))
  rfl a b) i
 simp only [so3Pt,eq_of_beq (c2_g k).1,eq_of_beq (c2_g k).2]
 cases so3Sign a i <;> cases so3Sign b (so3Perm a i) <;> simp
private lemma c2_U (n a b) : cubeRot n a * cubeRot n b = cubeRot n (c2_l a b) := by
 ext s : 2;exact c2_9 a b s.1
private lemma c2_H (a) : Function.Bijective (c2_l a) :=
 have i : Function.LeftInverse (c2_l (so3Inv a)) (c2_l a) := fun b => eq_of_beq
  (c2_2 (p := fun u v => c2_l (so3Inv u) (c2_l u v) == v) rfl a b)
 ⟨i.injective, Finite.injective_iff_surjective.1 i.injective⟩
private def rhoZPt (p : Fin 3 → ℤ) (i : Fin 3) : ℤ := match i with | 0 => p 0 | 1 => p 1 | 2 => -p 2
private def rhoZSym (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (p.1, p.2.1, -p.2.2)
private lemma rhoZPt_invol (p) : rhoZPt (rhoZPt p) = p := by ext i; fin_cases i <;> simp [rhoZPt]
private lemma rhoZPt_mem {n p} (h : p ∈ stickerFinset n) : rhoZPt p ∈ stickerFinset n := by
 convert signed_perm_mem_stickerFinset h 1 (fun | 2 => true | _ => false) using 1
 ext i;fin_cases i <;> rfl
private def rhoZ (n : ℕ) : Equiv.Perm (Sticker n) where
 toFun s := ⟨rhoZPt s.1, rhoZPt_mem s.2⟩
 invFun s := ⟨rhoZPt s.1, rhoZPt_mem s.2⟩
 left_inv s := Subtype.ext (rhoZPt_invol s.1)
 right_inv s := Subtype.ext (rhoZPt_invol s.1)
private lemma rhoZ_inv (n : ℕ) : (rhoZ n)⁻¹ = rhoZ n := rfl
private def locAxis (m : Fin 12) : Fin 3 := ⟨m.1 / 4, by omega⟩
private def locSide (m : Fin 12) : Bool := (m.1 % 4) / 2 == 1
private def locIsInv (m : Fin 12) : Bool := m.1 % 2 == 1
private def encLoc (a : Fin 3) (sd iv : Bool) : Fin 12 := ⟨4 * a.1 + 2 * (if sd then 1 else 0) + (if
 iv then 1 else 0), by have := a.2; cases sd <;> cases iv <;> simp <;> omega⟩
private def locInv (m) := encLoc (locAxis m) (locSide m) (!locIsInv m)
private lemma c2_O (a s v) :
 locAxis (encLoc a s v) = a ∧ locSide (encLoc a s v) = s ∧ locIsInv (encLoc a s v) = v := by
 fin_cases a <;> cases s <;> cases v <;> exact ⟨rfl,rfl,rfl⟩
private def qtmMove (n : ℕ) (r : Fin (n / 2)) (m : Fin 12) : Equiv.Perm (Sticker n) := sliceTurn n
 (locAxis m) (depthSlice n r (locSide m)) ^ (if locIsInv m then 3 else 1)
private lemma qtmMove_mem_sliceQuarter (n : ℕ) (r : Fin (n / 2)) (m : Fin 12) : qtmMove n r m ∈
 sliceQuarterGens n := by rw [(c2_u n).2]; exact ⟨(⟨(locIsInv m).toNat, by
  cases locIsInv m <;> simp⟩, locAxis m, r, locSide m), by
  cases h : locIsInv m <;> simp [qtmMove, c2_s, c2_k, h]⟩
private lemma qtmMove_mem_rubik (n : ℕ) (r : Fin (n / 2)) (m : Fin 12) : qtmMove n r m ∈ RubikGroup
 n := Subgroup.subset_closure (sliceQuarterGens_sub_singmaster n (qtmMove_mem_sliceQuarter n r m))
private lemma c2_n (n r m) : (qtmMove n r m)⁻¹ = qtmMove n r (locInv m) := by
 fin_cases m <;> exact sliceTurn_pow_inv n _ _ (by simp [locIsInv]) (by simp [locIsInv])
private lemma qtmMove_surj (n : ℕ) {g : Equiv.Perm (Sticker n)} (hg : g ∈ sliceQuarterGens n) : ∃ (r
 : Fin (n / 2)) (m : Fin 12), qtmMove n r m = g := by
 rw [(c2_u n).2] at hg;rcases hg with ⟨⟨b,a,r,d⟩,rfl⟩
 change Fin 2 at b;rcases c2_O a d (b == 1) with ⟨u,v,w⟩
 refine ⟨r,encLoc a d (b == 1),?_⟩;rw [qtmMove,u,v,w];fin_cases b <;> rfl
private lemma c2_c {n} {P : Equiv.Perm (Sticker n) → Prop} (D : P 1) (B : ∀ r m, P (qtmMove n r m))
 (C : ∀ a b, P a → P b → P (a * b)) {g} (A : g ∈ RubikGroup n) : P g :=
 (Subgroup.closure_induction (p := fun x _ => P x ∧ P x⁻¹)
  (fun _ h => let ⟨r, m, e⟩ := qtmMove_surj n h; e ▸ ⟨B r m, c2_n n r m ▸ B r _⟩)
  ⟨D, by simpa⟩ (fun _ _ _ _ a b => ⟨C _ _ a.1 b.1, by simpa using C _ _ b.2 a.2⟩)
  (fun _ _ a => ⟨a.2, by simpa using a.1⟩) (c2_J n ▸ A)).1
private def c2_pb (r : Fin 24) (a : Fin 3) : Fin 3 :=
 if so3Perm r 0 == a then 0 else if so3Perm r 1 == a then 1 else 2
private def so3ConjLoc (r m) :=
 let b := c2_pb r (locAxis m)
 encLoc b (xor (locSide m) (so3Sign r b)) (xor (locIsInv m) (so3Sign r b))
private def rhoZLoc (m : Fin 12) : Fin 12 :=
 let a := locAxis m
 encLoc a (if a == 2 then !locSide m else locSide m) (if a == 2 then locIsInv m else !locIsInv m)
private lemma inSliceLayer_depthSlice (n : ℕ) (a : Fin 3) (r : Fin (n / 2)) (sd : Bool) (p : Fin 3 →
 ℤ) : inSliceLayer n a (depthSlice n r sd) p = ((p a == if sd then depthVal n r.1 else -depthVal n
 r.1) || (r.1 == 0 && p a == if sd then (n : ℤ) else -(n : ℤ))) := by
 have:=r.2;rw [inSliceLayer,sliceCoord_depthSlice]
 cases sd <;> exact Bool.eq_iff_iff.2 (by simp [depthSlice];omega)
private lemma c2_nb (x y : ℤ) : (-x == y) = (x == -y) := Bool.eq_iff_iff.2 (by simp; omega)
private lemma cubeRot_conj_qtm (n : ℕ) (ρ : Fin 24) (r : Fin (n / 2)) (m : Fin 12) : cubeRot n ρ *
 qtmMove n r m * (cubeRot n ρ)⁻¹ = qtmMove n r (so3ConjLoc ρ m) := by
 set b:=c2_pb ρ (locAxis m);set g:=so3Sign ρ b
 rcases c2_O b (xor (locSide m) g) (xor (locIsInv m) g) with ⟨u,v,w⟩;ext s : 2
 set p:=so3Pt (so3Inv ρ) s.1;change so3Pt ρ (qtmMove n r m ⟨p,_⟩).1=(qtmMove n r _ s).1
 rw [qtmMove,qtmMove,so3ConjLoc,u,v,w,sliceTurn_pow_val,sliceTurn_pow_val]
 set L:=inSliceLayer n b (depthSlice n r (xor (locSide m) g)) s.1
 rw [show inSliceLayer n _ _ _=L by
   have h : (if g then -p (so3Perm ρ b) else p (so3Perm ρ b))=s.1 b :=
    congrFun (so3Pt_right_inv ρ s.1) b
   rw [(show ∀ x,so3Perm ρ (c2_pb ρ x)=x from fun x => by fin_cases ρ <;> fin_cases x <;> rfl)
    (locAxis m)] at h;have q : p (locAxis m)=if g then -s.1 b else s.1 b:=by
    by_cases z : g=true <;> simp [z] at h ⊢ <;> omega
   dsimp only [L];rw [inSliceLayer_depthSlice,inSliceLayer_depthSlice,q]
   cases locSide m <;> by_cases z : g=true <;> simp [z,c2_nb]]
 cases L;· exact so3Pt_right_inv ρ s.1
 have E x q : so3Pt ρ (axisRot x q) =
  axisRotPow (c2_pb ρ x) (if so3Sign ρ (c2_pb ρ x) then 3 else 1) (so3Pt ρ q):=by
  fin_cases x <;> fin_cases ρ <;> ext i <;> fin_cases i <;>
   first | rfl | exact neg_neg _ | exact (neg_neg _).symm
 have e : ∀ q,_=axisRotPow b (if g then 3 else 1) _:=E (locAxis m)
 have f:=axisRotPow_four b;dsimp [axisRotPow] at f
 cases locIsInv m <;> rcases g.eq_false_or_eq_true with z | z <;>
  simp [e,z,axisRotPow,p,so3Pt_right_inv,f]
private lemma rhoZ_conj_qtm (n : ℕ) (r : Fin (n / 2)) (m : Fin 12) : rhoZ n * qtmMove n r m * (rhoZ
 n)⁻¹ = qtmMove n r (rhoZLoc m) := by
 have A x d p : inSliceLayer n x (depthSlice n r d) (rhoZPt p)=inSliceLayer n x
  (depthSlice n r (if x == 2 then !d else d)) p:=by
   fin_cases x <;> [rfl;rfl;(cases d <;> simp [inSliceLayer_depthSlice,rhoZPt,c2_nb])]
 rcases c2_O (locAxis m) (if locAxis m == 2 then !locSide m else locSide m)
  (if locAxis m == 2 then locIsInv m else !locIsInv m) with ⟨u,v,w⟩;ext s : 2
 dsimp [rhoZ]
 rw [qtmMove,qtmMove,rhoZLoc,u,v,w,sliceTurn_pow_val,sliceTurn_pow_val,A]
 cases inSliceLayer n (locAxis m) _ s.1;· exact rhoZPt_invol s.1
 rw [if_pos rfl,if_pos rfl];clear u v w;generalize locAxis m=x,locIsInv m=c
 fin_cases x <;> cases c <;> ext i <;> fin_cases i <;> simp [rhoZPt,axisRotPow,axisRot]
private lemma c2_nm {n} (u : Equiv.Perm (Sticker n)) (h : ∀ r m, u * qtmMove n r m * u⁻¹ ∈
 RubikGroup n) {g} (A : g ∈ RubikGroup n) : u * g * u⁻¹ ∈ RubikGroup n := c2_c (P := fun x => u * x
  * u⁻¹ ∈ _) (by simp) h
 (fun _ _ x y => by simpa [mul_assoc] using mul_mem x y) A
private lemma cubeRot_norm_rubik {n : ℕ} (hn : 2 ≤ n) (ρ : Fin 24) {g : Equiv.Perm (Sticker n)} (hg
 : g ∈ RubikGroup n) : cubeRot n ρ * g * (cubeRot n ρ)⁻¹ ∈ RubikGroup n :=
 let _ := hn; c2_nm _ (fun r m => (cubeRot_conj_qtm n ρ r m).symm ▸ qtmMove_mem_rubik n r _) hg
private lemma rhoZ_norm_rubik {n : ℕ} (hn : 2 ≤ n) {g : Equiv.Perm (Sticker n)} (hg : g ∈ RubikGroup
 n) : rhoZ n * g * (rhoZ n)⁻¹ ∈ RubikGroup n :=
 let _ := hn; c2_nm _ (fun r m => (rhoZ_conj_qtm n r m).symm ▸ qtmMove_mem_rubik n r _) hg
private def edgeSqSum (n : ℕ) (Gf : Finset (Equiv.Perm (Sticker n))) (f : Equiv.Perm (Sticker n) →
 ℝ) (u : Equiv.Perm (Sticker n)) : ℝ := ∑ g ∈ Gf, (f g - f (g * u)) ^ 2
private lemma c2_S {G} [Group G] {H : Subgroup G} {F : Finset G} (hF : ∀ g, g ∈ F ↔ g ∈ H)
 (f : G → ℝ) {u} (A : u ∈ H) : ∑ g ∈ F, f (g * u) = ∑ g ∈ F, f g :=
 Finset.sum_bij (fun g _ => g * u) (fun _ h => (hF _).2 (mul_mem ((hF _).1 h) A))
  (fun _ _ _ _ => mul_right_cancel)
  (fun g h => ⟨g * u⁻¹, (hF _).2 (mul_mem ((hF _).1 h) (inv_mem A)), by simp⟩) fun _ _ => rfl
private lemma c2_W {B} [Fintype B] [DecidableEq B] (g : B → ℝ) (l : List B) :
 (l.map g).sum = ∑ b, (l.countP (· == b) : ℝ) * g b := by
 induction l with | nil => simp | cons a _ A =>
  simp_rw [List.countP_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib,← A]
  simp [ite_mul,add_comm]
private lemma edgeSqSum_word_le (n : ℕ) {H : Subgroup (Equiv.Perm (Sticker n))} {Gf : Finset
 (Equiv.Perm (Sticker n))} (hGf : ∀ g, g ∈ Gf ↔ g ∈ H) (f : Equiv.Perm (Sticker n) → ℝ) (w : List
 (Equiv.Perm (Sticker n))) (hw : ∀ u ∈ w, u ∈ H) : edgeSqSum n Gf f w.prod ≤ (w.length : ℝ) * (w.map
 (edgeSqSum n Gf f)).sum := by
 let t:=Fintype.ofFinset Gf hGf
 have e : edgeSqSum n Gf f=fun u => ∑ g ∈ @Set.toFinset _ (H : Set _) t,(f g - f (g*u)) ^ 2 :=
  funext fun _ => Finset.sum_congr (Finset.ext fun g =>
   (hGf g).trans (@Set.mem_toFinset _ _ t g).symm) fun _ _ => rfl
 rw [e];exact @word_dirichlet_le _ _ H t f w hw
private lemma rhoZ_sum_edgeSqSum_qtm (n : ℕ) (Gf : Finset (Equiv.Perm (Sticker n))) (f : Equiv.Perm
 (Sticker n) → ℝ) (r : Fin (n / 2)) : ∑ m : Fin 12, edgeSqSum n Gf f (rhoZ n * qtmMove n r m * (rhoZ
 n)⁻¹) = ∑ m : Fin 12, edgeSqSum n Gf f (qtmMove n r m) := by
 have i m : rhoZLoc (rhoZLoc m)=m:=by fin_cases m <;> rfl
 simp only [rhoZ_conj_qtm];exact Fintype.sum_equiv ⟨rhoZLoc,rhoZLoc,i,i⟩ _ _ fun _ => rfl
private def centralMove (d : ℕ) (g : Fin 6) : Equiv.Perm (Sticker (2 * d + 1)) := sliceTurn (2 * d +
 1) ⟨g.1 / 2, by omega⟩ ⟨d, by omega⟩ ^ (if g.1 % 2 == 1 then 3 else 1)
private lemma c2_3 (d : ℕ) (g : Fin 6) :
 (cubeRot (2 * d + 1) (c2_d g))⁻¹ * centralMove d g ∈ RubikGroup (2 * d + 1) := by
 let n:=2*d+1;let a : Fin 3:=⟨g.1 / 2,by omega⟩;let e:=if g.1 % 2 == 1 then 3 else 1
 let W c:=wideTurn n a c d ^ e;have w c:=inv_mem (pow_mem (c2_P n a c d (by omega)) e)
 suffices cubeRot n (c2_d g)=centralMove d g*(W false*W true) by
  rw [this];simpa [mul_assoc] using mul_mem (w true) (w false)
 ext s : 2;obtain ⟨k,D⟩ : ∃ k,inSliceLayer n a k s.1:=by
  rcases (mem_stickerFinset_iff (by omega) s.1).1 s.2 with ⟨b,E,r⟩
  if h : a=b then exact ⟨⟨if s.1 a=n then 2*d else 0,by split_ifs <;> omega⟩,by
   rcases eq_or_eq_neg_of_abs_eq (h ▸ E) with q | q <;> simp [inSliceLayer,q,n];omega⟩
  else exact let ⟨k,q⟩:=sliceCoord_of_abs_lt_parity (r a h).1 (r a h).2
   ⟨k,by simp [inSliceLayer,q]⟩
 have B j : inSliceLayer n a j s.1 ↔ j=k :=
  ⟨fun h => by by_contra p;simp_all [inSliceLayer_disjoint n a p _ h],(· ▸ D)⟩
 have:=k.2
 have C c : inWideBlock n a c d s.1=true ↔ if c then d < k.1 else k.1 < d:=by
  cases c <;> simp [inWideBlock_iff,B];omega
 have A c u : (W c u).1 a=u.1 a:=by rw [wideTurn_pow_val];split_ifs <;> simp [axisRotPow_self]
 dsimp [cubeRot,centralMove]
 rw [sliceTurn_pow_val,inSliceLayer_of_coord_eq a _ ((A _ _).trans (A _ s)),wideTurn_pow_val,
  inWideBlock_of_coord_eq a _ _ (A _ s),wideTurn_pow_val,show so3Pt (c2_d g) s.1 =
   axisRotPow a e s.1 by fin_cases g <;> ext i <;> fin_cases i <;> first | rfl | exact (neg_neg
    _).symm]
 have hd_eq : inSliceLayer (2*d+1) a ⟨d,by omega⟩ s.1=true ↔ d=k.1 :=
  by simp [B,Fin.ext_iff,n]
 by_cases l : k.1 < d
 · rw [if_neg (mt hd_eq.1 (by omega)),if_pos ((C false).2 l),
     if_neg (mt (C true).1 (by simp;omega))]
 · by_cases r : d < k.1
   · rw [if_neg (mt hd_eq.1 (by omega)),if_neg (mt (C false).1 l),if_pos ((C true).2 r)]
   · rw [if_pos (hd_eq.2 (by omega)),if_neg (mt (C false).1 l),if_neg (mt (C true).1 r)]
private lemma centralMove_mem_allSliceQuarter (d : ℕ) (g : Fin 6) :
    centralMove d g ∈ allSliceQuarterGens (2 * d + 1) :=
  ⟨⟨g.1 / 2, by omega⟩, ⟨d, by omega⟩, _, _,
    by fin_cases g <;> simp, isSliceTurn_sliceTurn _ _ _, rfl⟩
private lemma centralMove_mem_allSlice (d : ℕ) (g : Fin 6) :
    centralMove d g ∈ AllSliceRubikGroup (2 * d + 1) :=
  Subgroup.subset_closure (allSliceQuarterGens_sub_allSlice _ (centralMove_mem_allSliceQuarter d g))
private def c2_o (d) (a : Fin 3) (s : Bool) : Sticker (2 * d + 1) :=
 ⟨mkStickerPoint _ (a, s, ⟨d, by omega⟩, ⟨d, by omega⟩), Finset.mem_image_of_mem _ (Finset.mem_univ
 _)⟩
private lemma c2_r (d a s i) :
 (c2_o d a s).1 i = if i = a then if s then (2 * d + 1 : ℤ) else -(2 * d + 1) else 0 := by
 have:=(sliceCoord_eq_zero_iff (n:=2*d+1) (k:=d)).2 (by omega)
 fin_cases a <;> fin_cases i <;> cases s <;> simp [c2_o,mkStickerPoint,this]
private lemma rubik_fixes_faceCenter (d : ℕ) {g : Equiv.Perm (Sticker (2 * d + 1))} (hg : g ∈
 RubikGroup (2 * d + 1)) (a : Fin 3) (sd : Bool) : g ⟨mkStickerPoint (2 * d + 1) (a, sd, ⟨d, by
 omega⟩, ⟨d, by omega⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ = ⟨mkStickerPoint (2 * d +
 1) (a, sd, ⟨d, by omega⟩, ⟨d, by omega⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ :=
 c2_c (P := fun x => x (c2_o d a sd) = c2_o d a sd) rfl (fun r m => Subtype.ext (by
  change (qtmMove _ r m _).1 = _; rw [qtmMove, sliceTurn_pow_val]; set p := (c2_o d a sd).1
  cases l : inSliceLayer _ (locAxis m) _ p;· rfl
  rw [show locAxis m = a by by_contra e; have := r.2; cases locSide m <;>
   simp [inSliceLayer_depthSlice, p, c2_r, e, depthVal] at l <;> omega]
  have A : axisRot a p = p := funext fun i => by
   fin_cases a <;> fin_cases i <;> simp [axisRot, p, c2_r]
  cases locIsInv m <;> simp [axisRotPow, A]))
  (fun _ _ u v => (congrArg _ v).trans u) hg
private lemma c2_8 (n r) : ((c2_m r).map (cubeRot n <| c2_d ·)).prod = cubeRot n r := by
 have e (l : List (Fin 6)) : (l.map (cubeRot n <| c2_d ·)).prod =
  cubeRot n (l.foldr (c2_l ∘ c2_d) 0):=by induction l with
  | nil => ext s : 2;ext i;fin_cases i <;> rfl | cons _ _ A => simp [A,c2_U]
 rw [e];congr 1;fin_cases r <;> rfl
private lemma odd_allSlice_decomp {d : ℕ} (hd : 1 ≤ d) : (∀ ρ : Fin 24, cubeRot (2 * d + 1) ρ ∈
 AllSliceRubikGroup (2 * d + 1)) ∧ (∀ g ∈ AllSliceRubikGroup (2 * d + 1), ∃! p : Fin 24 × RubikGroup
 (2 * d + 1), g = cubeRot (2 * d + 1) p.1 * p.2.1) ∧ (∀ g ∈ AllSliceRubikGroup (2 * d + 1), ∀ k ∈
 RubikGroup (2 * d + 1), g * k * g⁻¹ ∈ RubikGroup (2 * d + 1)) ∧ Nat.card (AllSliceRubikGroup (2 * d
 + 1)) = 24 * Nat.card (RubikGroup (2 * d + 1)) := by
 open Subgroup in
 let n:=2*d+1;let C:=cubeRot n;let A:=AllSliceRubikGroup n
 let R:=RubikGroup n;let N:=cubeRot_norm_rubik (n:=n) (by omega)
 have B:=closure_mono (singmasterGens_sub_allSlice n)
 have D : C 0=1:=by ext s : 2;ext i;fin_cases i <;> rfl
 have F r : C r ∈ A:=by
  dsimp [C];rw [← c2_8];exact list_prod_mem (List.forall_mem_map.2 fun g _ => by
   have h : centralMove d g*((cubeRot n (c2_d g))⁻¹ * centralMove d g)⁻¹ ∈ A:=mul_mem
    (subset_closure ⟨_,⟨d,by omega⟩,_,_,by split_ifs <;> simp,by split_ifs <;> simp,
     isSliceTurn_sliceTurn n _ _,rfl⟩) (inv_mem (B (c2_3 d g)))
   rwa [mul_inv_rev,inv_inv,mul_inv_cancel_left] at h)
 have H {g} (hg : g ∈ A) : ∃ p : _ × R,g=C p.1*p.2.1:=by
  change g ∈ Subgroup.closure _ at hg;rw [(c2_Z n).1,← c2_M] at hg
  induction hg using closure_induction with
  | one => exact ⟨(0,1),by simp [D]⟩
  | mem _ h =>
   rcases h with ⟨⟨b,a,k⟩,rfl⟩
   if hk : 2*k.1+1 ≠ n then
    rcases depthSlice_surj k hk with ⟨r,s,rfl⟩
    exact ⟨(0,⟨_,by
     dsimp [R];rw [← c2_J,(c2_u n).2];exact subset_closure ⟨(b,a,r,s),rfl⟩⟩),
     by simp [D,c2_s,c2_D]⟩
   else
    have : b.1 < 2:=b.2;let i : Fin 6:=⟨2*a.1+b.1,by omega⟩
    exact ⟨(c2_d i,⟨_,c2_3 d i⟩),by
     rw [mul_inv_cancel_left,show k=⟨d,by omega⟩ from Fin.ext (by simp [n] at hk;omega)]
     exact congrArg₂ (sliceTurn n · _ ^ ·) (Fin.ext (by dsimp [i];omega))
      (by dsimp [centralMove,c2_k,i];split_ifs <;> simp_all <;> omega)⟩
  | mul _ _ _ _ u v => rcases u,v with ⟨⟨⟨a,j⟩,rfl⟩,⟨b,k⟩,rfl⟩;exact ⟨(c2_l a b,
   ⟨_,mul_mem (N (so3Inv b) j.2) k.2⟩),by simp [C,← c2_U,← cubeRot_inv,mul_assoc]⟩
  | inv _ _ u => exact let ⟨⟨a,k⟩,e⟩:=u
   ⟨(so3Inv a,⟨_,N a (inv_mem k.2)⟩),by simp [e,C,← cubeRot_inv,mul_assoc]⟩
 have E {p q : _ × R} (h : C p.1*p.2.1=C q.1*q.2.1) : p=q:=by
  suffices r : p.1=q.1 from Prod.ext r (Subtype.ext (mul_left_cancel (r ▸ h)))
  by_contra w;refine absurd (c2_b.2 fun i => ?_) (by simpa [w] using c2_2 (p:=fun a b =>
   a == b || !c2_a 3 fun i => so3Perm a i == so3Perm b i && so3Sign a i == so3Sign b i) rfl p.1 q.1)
  have e:=congrFun (congrArg (Subtype.val <| · (c2_o d (so3Perm p.1 i) true)) h) i
  have G (r : R) a : r.1 (c2_o d a true)=c2_o d a true:=rubik_fixes_faceCenter d r.2 a true
  simp only [Equiv.Perm.mul_apply,G] at e
  dsimp [C,cubeRot,so3Pt] at e;rw [c2_r,c2_r] at e;split_ifs at e <;> simp_all <;> omega
 exact ⟨F,fun _ h => let ⟨p,e⟩:=H h;⟨p,e,fun _ q => E (q.symm.trans e)⟩,
  fun _ h _ k => let ⟨p,e⟩:=H h;e ▸ by
   simpa [mul_assoc] using N p.1 (mul_mem (mul_mem p.2.2 k) (inv_mem p.2.2)),
  (Nat.card_congr ⟨fun p : Fin 24 × R => (⟨_,mul_mem (F p.1) (B p.2.2)⟩ : A),
   fun g => (H g.2).choose,fun p => E (H (mul_mem (F p.1) (B p.2.2))).choose_spec.symm,
   fun g => Subtype.ext (H g.2).choose_spec.symm⟩).symm.trans
   (by rw [Nat.card_prod,Nat.card_fin])⟩
private lemma edgeSqSum_inv (n : ℕ) {H : Subgroup (Equiv.Perm (Sticker n))}
    {Gf : Finset (Equiv.Perm (Sticker n))} (hGf : ∀ g, g ∈ Gf ↔ g ∈ H)
    (f : Equiv.Perm (Sticker n) → ℝ) {u : Equiv.Perm (Sticker n)} (hu : u ∈ H) :
    edgeSqSum n Gf f u⁻¹ = edgeSqSum n Gf f u := by
  unfold edgeSqSum
  refine Finset.sum_bij (fun g _ => g*u⁻¹)
    (fun g hg => (hGf _).mpr (mul_mem ((hGf _).mp hg) (inv_mem hu)))
    (fun _ _ _ _ h => mul_right_cancel h)
    (fun g hg => ⟨g*u,(hGf _).mpr (mul_mem ((hGf _).mp hg) hu),by simp⟩)
    (fun g _ => by simp only [mul_assoc,inv_mul_cancel,mul_one];ring)
private lemma odd_allSlice_quotient_gap {d : ℕ} (hd : 1 ≤ d) {Af : Finset (Equiv.Perm (Sticker (2 *
 d + 1)))} (hAf : ∀ g, g ∈ Af ↔ g ∈ AllSliceRubikGroup (2 * d + 1)) (f : Equiv.Perm (Sticker (2 * d
 + 1)) → ℝ) (hinv : ∀ g ∈ AllSliceRubikGroup (2 * d + 1), ∀ k ∈ RubikGroup (2 * d + 1), f (g * k) =
 f g) (hmean : ∑ g ∈ Af, f g = 0) : ∑ g ∈ Af, f g ^ 2 ≤ 6 * ((2 : ℝ)⁻¹ * ∑ m : Fin 6, edgeSqSum (2 *
 d + 1) Af f (centralMove d m)) := by
 open Finset List in
 rcases odd_allSlice_decomp hd with ⟨A,hu,hn,_⟩
 let E:=edgeSqSum (2*d+1) Af f;let C:=cubeRot (2*d+1);let M:=centralMove d
 have D {g} (hg : g ∈ AllSliceRubikGroup _) : ∑ r,f (g*C r) = ∑ r,f (C r):=by
  rcases hu g hg with ⟨⟨a,k⟩,rfl,_⟩
  refine (sum_congr rfl fun r _ => ?_).trans (Fintype.sum_bijective _ (c2_H a) _ _ fun _ => rfl)
  dsimp [C];rw [← c2_U,← hinv _ (mul_mem (A a) (A r)) _ (hn _ (inv_mem (A r)) _ k.2)]
  congr 1;group
 have z : ∑ r,f (C r)=0:=by
  simpa [(card_ne_zero.2 ⟨1,(hAf 1).2 (one_mem _)⟩)] using
   (sum_congr rfl fun _ h => (D ((hAf _).1 h)).symm).trans
    (sum_comm.trans (sum_eq_zero fun r _ => (c2_S hAf f (A r)).trans hmean))
 have G m : E (C (c2_d m))=E (M m):=sum_congr rfl fun g h => by
  rw [← mul_inv_cancel_left (C _) (M m),← mul_assoc,
   hinv _ (mul_mem ((hAf g).1 h) (A _)) _ (c2_3 d m)]
 have B : ∑ r,E (C r) ≤ ∑ _ : Fin 24,6 * ∑ m,E (M m):=sum_le_sum fun r _ =>
  (c2_8 _ r ▸ edgeSqSum_word_le _ hAf f _ (forall_mem_map.2 fun _ _ => A _)).trans (by
   dsimp [E,C] at G;simp only [length_map,List.map_map,Function.comp_def,G,
    c2_W (edgeSqSum _ Af f <| M ·),mul_sum]
   exact Finset.sum_le_sum fun m _ => by
    rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_ble_eq_true (c2_2
     (p:=fun r m => Nat.ble ((c2_m r).length*(c2_m r).countP (· == m)) 6) rfl r m))
     (sum_nonneg fun _ _ => sq_nonneg _))
 have F r : E (C r)=2 * ∑ g ∈ Af,f g ^ 2 - 2 * ∑ g ∈ Af,f g*f (g*C r):=by
  simp_rw [E,edgeSqSum,sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum]
  rw [c2_S hAf (fun x => f x ^ 2) (A r)];ring
 simp only [F,sum_sub_distrib,← mul_sum,show ∑ r,∑ g ∈ Af,f g*f (g*C r)=0 from
  sum_comm.trans (sum_eq_zero fun _ h => by rw [← mul_sum,D ((hAf _).1 h),z,mul_zero]),
  sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,E] at B;norm_num at B ⊢;linarith
private def symAxisRot (a : Fin 3) (iv : Bool) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
 let (x, y, z) := p
 if iv then match a with | 0 => (x, z, -y) | 1 => (-z, y, x) | 2 => (y, -x, z)
 else match a with | 0 => (x, -z, y) | 1 => (z, y, -x) | 2 => (-y, x, z)
private def symCoord (a : Fin 3) (p : ℤ × ℤ × ℤ) : ℤ := match a with
 | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
private def codeSh (c : Fin 36) : Fin 3 := ⟨c.1 / 12, by omega⟩
private def codeLoc (c : Fin 36) : Fin 12 := ⟨c.1 % 12, by omega⟩
private def codeInv (c : Fin 36) : Fin 36 := ⟨12 * (codeSh c).1 + (locInv (codeLoc c)).1, by
 have := (codeSh c).2; have := (locInv (codeLoc c)).2; omega⟩
private def symStep (c : Fin 36) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
 let sh := codeSh c
 let m := codeLoc c
 let mag : ℤ := if sh = 0 then 3 else if sh = 1 then 2 else 1
 let tgt : ℤ := if locSide m then mag else -mag
 let hit : Bool := (symCoord (locAxis m) p == tgt) || (sh.1 == 0 && symCoord (locAxis m) p == if
  locSide m then 4 else -4)
 if hit then symAxisRot (locAxis m) (locIsInv m) p else p
private def symEval (w : List (Fin 36)) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := w.foldr symStep p
private def symInvW (w : List (Fin 36)) : List (Fin 36) := w.reverse.map codeInv
private def symConjW (u w : List (Fin 36)) : List (Fin 36) := u ++ w ++ symInvW u
private def shCount (sh : Fin 3) (w : List (Fin 36)) : ℕ := (w.filter fun c => codeSh c ==
 sh).length
private lemma c2_G (c) : codeSh (codeInv c) = codeSh c ∧ codeLoc (codeInv c) = locInv (codeLoc c)
 := by fin_cases c <;> exact ⟨rfl, rfl⟩
private lemma symEval_inv (w : List (Fin 36)) (p : ℤ × ℤ × ℤ) : symEval (symInvW w) (symEval w p) =
 p := by
 have s c q : symStep (codeInv c) (symStep c q)=q:=by
  rcases c2_O (locAxis (codeLoc c)) (locSide (codeLoc c)) (!locIsInv (codeLoc c)) with ⟨x,y,z⟩
  simp only [symStep,(c2_G c).1,(c2_G c).2,locInv,x,y,z];clear x y z
  generalize locAxis (codeLoc c)=a,locIsInv (codeLoc c)=b
  have r : symCoord a (symAxisRot a b q)=symCoord a q:=by fin_cases a <;> cases b <;> rfl
  cases t : ((symCoord a q == _) || _);· simp only [Bool.false_eq_true,if_false,t]
  rw [if_pos rfl,r,t,if_pos rfl];fin_cases a <;> cases b <;> simp [symAxisRot]
 induction w with | nil => rfl | cons _ _ A => simpa [symInvW,symEval,s] using A
private lemma shCount_append (sh : Fin 3) (w₁ w₂ : List (Fin 36)) : shCount sh (w₁ ++ w₂) = shCount
 sh w₁ + shCount sh w₂ := by simp [shCount]
private lemma shCount_inv (sh : Fin 3) (w : List (Fin 36)) : shCount sh (symInvW w) = shCount sh w
 := by simp [shCount, symInvW, List.filter_map, Function.comp_def, fun c => (c2_G c).1]
private def realizeCode (n) (A : Fin 3 → Fin (n / 2)) (c) := qtmMove n (A (codeSh c)) (codeLoc c)
private def realizeWord (n : ℕ) (shMap : Fin 3 → Fin (n / 2)) (w : List (Fin 36)) : Equiv.Perm
 (Sticker n) := (w.map (realizeCode n shMap)).prod
private lemma realizeWord_mem_rubik (n : ℕ) (shMap : Fin 3 → Fin (n / 2)) (w : List (Fin 36)) :
 realizeWord n shMap w ∈ RubikGroup n :=
 list_prod_mem (List.forall_mem_map.2 fun _ _ => qtmMove_mem_rubik n _ _)
private lemma realizeWord_append (n : ℕ) (shMap : Fin 3 → Fin (n / 2)) (w₁ w₂ : List (Fin 36)) :
 realizeWord n shMap (w₁ ++ w₂) = realizeWord n shMap w₁ * realizeWord n shMap w₂ := by
 simp [realizeWord]
private lemma realizeWord_inv (n : ℕ) (shMap : Fin 3 → Fin (n / 2)) (w : List (Fin 36)) :
 realizeWord n shMap (symInvW w) = (realizeWord n shMap w)⁻¹ := by
 induction w with | nil => rfl | cons c _ A =>
  simp [symInvW,realizeWord,realizeCode,(c2_G c).1,(c2_G c).2,← c2_n] at A ⊢;simp [A]
private lemma so3_sum_edgeSqSum_word (n : ℕ) {Gf : Finset (Equiv.Perm (Sticker n))} (hGf : ∀ g, g ∈
 Gf ↔ g ∈ RubikGroup n) (f : Equiv.Perm (Sticker n) → ℝ) (shMap : Fin 3 → Fin (n / 2)) (k L M : ℕ)
 (w : List (Fin 36)) (hdom : ∀ c ∈ w, (codeSh c).1 < k) (hlen : w.length ≤ L) (hm : ∀ sh : Fin 3,
 sh.1 < k → shCount sh w ≤ M) (hinj : ∀ s₁ s₂ : Fin 3, s₁.1 < k → s₂.1 < k → shMap s₁ = shMap s₂ →
 s₁ = s₂) : ∑ ρ : Fin 24, edgeSqSum n Gf f (cubeRot n ρ * realizeWord n shMap w * (cubeRot n ρ)⁻¹) ≤
 2 * (L : ℝ) * (M : ℝ) * ∑ r : Fin (n / 2), ∑ m : Fin 12, edgeSqSum n Gf f (qtmMove n r m) := by
 open Finset List in
 let E:=edgeSqSum n Gf f;let Q r := ∑ m,E (qtmMove n r m)
 let F u c:=qtmMove n (shMap (codeSh c)) (so3ConjLoc u (codeLoc c))
 have C g : 0 ≤ E g:=sum_nonneg fun _ _ => sq_nonneg _
 have sq c : ∑ u,E (F u c)=2*Q (shMap (codeSh c)):=by
  dsimp [F,Q];generalize shMap (codeSh c)=r,codeLoc c=m
  let B a:=(finRange 24).flatMap fun u => [so3ConjLoc u a,locInv (so3ConjLoc u a)]
  have H u : E (qtmMove n r (locInv u))=E (qtmMove n r u):=by
   dsimp [E,edgeSqSum]
   rw [← c2_n,← c2_S hGf (fun g => (f g - f (g*_)) ^ 2) (qtmMove_mem_rubik n r u)]
   exact sum_congr rfl fun _ _ => by rw [mul_inv_cancel_right];ring
  have e : ((B m).map (E <| qtmMove n r ·)).sum=2 * ∑ u,E (qtmMove n r (so3ConjLoc u m)):=by
   rw [Fin.sum_univ_def];dsimp [B];induction finRange 24 with
   | nil => simp | cons _ _ A => simp [A,H];ring
  rw [c2_W,sum_congr rfl fun b _ => by rw [eq_of_beq (c2_2 (p:=fun a b =>
   (B a).countP (· == b) == 4) rfl m b)],← mul_sum] at e;norm_num at e;linarith
 refine le_trans (Finset.sum_le_sum fun u _ => show E _ ≤ (L : ℝ)*(w.map (E <| F u ·)).sum by
  rw [show _*_*_=(w.map (F u)).prod by
   simpa [F,realizeWord,realizeCode,List.map_map,Function.comp_def,cubeRot_conj_qtm] using
    map_list_prod (MulAut.conj (cubeRot n u)) (w.map (realizeCode n shMap))]
  refine le_trans (edgeSqSum_word_le n hGf f _ (forall_mem_map.2 fun _ _ =>
   qtmMove_mem_rubik n _ _)) ?_
  simp only [length_map,List.map_map];exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hlen)
   (List.sum_nonneg (forall_mem_map.2 fun _ _ => C _))) ?_
 rw [← mul_sum,show ∑ u,(w.map (E <| F u ·)).sum=2*((w.map (shMap ∘ codeSh)).map Q).sum by
  clear hdom hlen hm;induction w with | nil => simp | cons _ _ A =>
   simp [sum_add_distrib,A,sq,mul_add],c2_W,mul_left_comm (L : ℝ),← mul_assoc 2,
  mul_assoc (2*(L : ℝ)),mul_sum _ _ (M : ℝ)]
 refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
  (Nat.cast_le.2 ?_) (Finset.sum_nonneg fun _ _ => C _)) (mul_nonneg zero_le_two L.cast_nonneg)
 rw [countP_map,countP_eq_length_filter];cases h : w.filter _ with | nil => simp | cons c _ =>
  rcases List.mem_filter.1 (h ▸ List.mem_cons_self) with ⟨D,e⟩;rw [← h]
  refine (congrArg length (filter_congr fun x G => Bool.eq_iff_iff.2 ?_)).trans_le (hm _ (hdom c D))
  simp only [Function.comp_apply,beq_iff_eq] at e ⊢
  exact e ▸ ⟨hinj _ _ (hdom x G) (hdom c D),congrArg shMap⟩
private def ptFCode (n : ℕ) (shMap : Fin 3 → Fin (n / 2)) (k : ℕ) (x : ℤ) : Fin 11 := if x = (n : ℤ)
 then 10 else if x = -(n : ℤ) then 0 else if x = (n : ℤ) - 1 then 9 else if x = -((n : ℤ) - 1) then
 1 else if 2 ≤ k ∧ x = depthVal n (shMap 1).1 then 8 else if 2 ≤ k ∧ x = -depthVal n (shMap 1).1
 then 2 else if 3 ≤ k ∧ x = depthVal n (shMap 2).1 then 7 else if 3 ≤ k ∧ x = -depthVal n (shMap
 2).1 then 3 else if x = 0 then 5 else if 0 < x then 6 else 4
private lemma ptFCode_spec {n : ℕ} (hn : 2 ≤ n) (shMap : Fin 3 → Fin (n / 2)) (k : ℕ) (h1 : 2 ≤ k →
 1 ≤ (shMap 1).1) (h2 : 3 ≤ k → (shMap 1).1 < (shMap 2).1) (x : ℤ) : ((ptFCode n shMap k x).1 = 10 ↔
 x = (n : ℤ)) ∧ ((ptFCode n shMap k x).1 = 0 ↔ x = -(n : ℤ)) ∧ ((ptFCode n shMap k x).1 = 9 ↔ x = (n
 : ℤ) - 1) ∧ ((ptFCode n shMap k x).1 = 1 ↔ x = -((n : ℤ) - 1)) ∧ ((ptFCode n shMap k x).1 = 8 ↔ 2 ≤
 k ∧ x = depthVal n (shMap 1).1) ∧ ((ptFCode n shMap k x).1 = 2 ↔ 2 ≤ k ∧ x = -depthVal n (shMap
 1).1) ∧ ((ptFCode n shMap k x).1 = 7 ↔ 3 ≤ k ∧ x = depthVal n (shMap 2).1) ∧ ((ptFCode n shMap k
 x).1 = 3 ↔ 3 ≤ k ∧ x = -depthVal n (shMap 2).1) ∧ ((ptFCode n shMap k x).1 = 5 ↔ x = 0) ∧ (5 <
 (ptFCode n shMap k x).1 ↔ 0 < x) := by
 have:=(shMap 1).2;have:=(shMap 2).2
 unfold ptFCode;split_ifs <;>
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (dsimp [depthVal] at *;omega)
private lemma ptFCode_neg {n : ℕ} (hn : 2 ≤ n) (shMap : Fin 3 → Fin (n / 2)) (k : ℕ) (h1 : 2 ≤ k → 1
 ≤ (shMap 1).1) (h2 : 3 ≤ k → (shMap 1).1 < (shMap 2).1) (x : ℤ) : ptFCode n shMap k (-x) = ⟨10 -
 (ptFCode n shMap k x).1, by omega⟩ := by
 rcases ptFCode_spec hn shMap k h1 h2 (-x) with ⟨J,H,G,F,E,D,C,B,A,_⟩
 ext;dsimp;conv_rhs => unfold ptFCode
 split_ifs <;> [rw [H.2];rw [J.2];rw [F.2];rw [G.2];rw [D.2];rw [E.2];rw [B.2];rw [C.2];
  rw [A.2];skip;skip] <;> clear J H G F E D C B A <;> first | omega |
  (simp only [ptFCode,neg_eq_iff_eq_neg,neg_neg,neg_zero,if_false, *];split_ifs <;> omega)
private def c2_q (s : ℕ) (d : Bool) (f : ℕ) : Bool :=
 (f == if d then 9 - s else 1 + s) || (s == 0 && f == if d then 10 else 0)
private lemma c2_fh {n B k} (A : 2 ≤ n) (h0 : (B 0).1 = 0) (D : 2 ≤ k → 1 ≤ (B 1).1) (E : 3 ≤ k → (B
 1).1 < (B 2).1) {c} (C : (codeSh c).1 < k) (p) : inSliceLayer n (locAxis (codeLoc c)) (depthSlice n
 (B (codeSh c)) (locSide (codeLoc c))) p = c2_q (codeSh c).1 (locSide (codeLoc c)) (ptFCode n B k (p
 (locAxis (codeLoc c)))).1 := by
 have:=ptFCode_spec A B k D E (p (locAxis (codeLoc c)))
 have : 2 ≤ k → (B 1).1 ≠ 0:=fun h => by have:=D h;omega
 have : 3 ≤ k → (B 2).1 ≠ 0:=fun h => by have:=E h;omega
 have : (codeSh c).1+1 ≤ k:=C;generalize codeSh c=s at this ⊢;exact Bool.eq_iff_iff.2 (by
  fin_cases s <;> cases locSide (codeLoc c) <;>
   simp_all [c2_q,inSliceLayer_depthSlice,depthVal])
private def embVal (n : ℕ) (shMap : Fin 3 → Fin (n / 2)) (v : ℤ) : ℤ := if v = 4 then (n : ℤ) else
 if v = -4 then -(n : ℤ) else if v = 3 then (n : ℤ) - 1 else if v = -3 then -((n : ℤ) - 1) else if v
 = 2 then depthVal n (shMap 1).1 else if v = -2 then -depthVal n (shMap 1).1 else if v = 1 then
 depthVal n (shMap 2).1 else if v = -1 then -depthVal n (shMap 2).1 else 0
private lemma embVal_neg (n : ℕ) (shMap : Fin 3 → Fin (n / 2)) (v : ℤ) : embVal n shMap (-v) =
 -embVal n shMap v := by
 if h : |v| ≤ 4 then rcases abs_le.1 h;interval_cases v <;> simp [embVal]
 else rw [abs_le] at h;unfold embVal;(repeat rw [if_neg (by omega)]);rfl
private def embSymPt (n : ℕ) (shMap : Fin 3 → Fin (n / 2)) (p : ℤ × ℤ × ℤ) : Fin 3 → ℤ
 | 0 => embVal n shMap p.1 | 1 => embVal n shMap p.2.1 | 2 => embVal n shMap p.2.2
private lemma c2_p (n A p i) : embSymPt n A p i = embVal n A (symCoord i p) := by
 fin_cases i <;> rfl
private lemma embSymPt_mem {n} (hn : 2 ≤ n) (A) {p} (B : Odd n ∨ ∀ i, symCoord i p ≠ 0)
 (C : ∃ a, |symCoord a p| = 4 ∧ ∀ i ≠ a, |symCoord i p| ≤ 3) : embSymPt n A p ∈ stickerFinset n :=
 let ⟨a, E, r⟩ := C; (mem_stickerFinset_iff (by omega) _).2 ⟨a, by
  rcases eq_or_eq_neg_of_abs_eq E with h | h <;> simp [c2_p, h, embVal], fun i D => by
  have := abs_le.1 (r i D); have := (A 1).2; have := (A 2).2; rw [c2_p]; unfold embVal depthVal
  have h := B.imp_right (· i); split_ifs <;> refine ⟨abs_lt.2 ?_, ?_⟩ <;>
   (rcases h with ⟨_, rfl⟩ | _; all_goals omega)⟩
private def c2_i (k) (u : ℤ) := |u| ≤ 4 ∧ (k ≤ 2 → |u| ≠ 1) ∧ (k ≤ 1 → |u| ≠ 2)
private lemma c2_0 {n} (A : 2 ≤ n) {B k} (C : 2 ≤ k → 1 ≤ (B 1).1) (D : 3 ≤ k → (B 1).1 < (B 2).1)
 {x} (hx : c2_i k x) : (ptFCode n B k (embVal n B x)).1 = (x + if x = 0 then 5 else if 0 < x then 6
 else 4).toNat := by
 have:=ptFCode_spec A B k C D (embVal n B x);rcases hx with ⟨l,u,v⟩;rcases abs_le.1 l
 interval_cases x <;> simp_all [embVal] <;> omega
private lemma c2_1 {n B k p q} (A : 2 ≤ n) (E : 2 ≤ k → 1 ≤ (B 1).1)
 (F : 3 ≤ k → (B 1).1 < (B 2).1) (C : ∀ a, c2_i k (symCoord a p))
 (D : ∀ a, c2_i k (symCoord a q)) (h : embSymPt n B p = embSymPt n B q) : p = q :=
 have c a : symCoord a p = symCoord a q := by
  rcases abs_le.1 (C a).1, abs_le.1 (D a).1 with ⟨⟨_, _⟩, _, _⟩
  have e := c2_0 A E F (C a); rw [← c2_p, congrFun h a, c2_p, c2_0 A E F (D a)] at e
  split_ifs at e <;> omega
 Prod.ext (c 0) (Prod.ext (c 1) (c 2))
private lemma c2_K {n B k} (A : 2 ≤ n) (F : (B 0).1 = 0) (G : 2 ≤ k → 1 ≤ (B 1).1) (H : 3 ≤ k → (B
 1).1 < (B 2).1) {c} (D : (codeSh c).1 < k) {p} (C : ∀ a, c2_i k (symCoord a p)) (E : embSymPt n B p
 ∈ stickerFinset n) : (realizeCode n B c ⟨embSymPt n B p, E⟩).1 = embSymPt n B (symStep c p) := by
 dsimp only [realizeCode,qtmMove,symStep];rw [sliceTurn_pow_val,c2_fh A F G H D,
  show (ptFCode n B k _).1=_ from c2_p n B p _ ▸ c2_0 A G H (C _)]
 have f z (l : -4 ≤ z) (r : z ≤ 4) (s : Fin 3) d : let v : ℤ := if s=0 then 3 else if s=1 then 2
  else 1;c2_q s.1 d (z+if z=0 then 5 else if 0 < z then 6 else 4).toNat =
   ((z == if d then v else -v) || (s.1 == 0 && z == if d then 4 else -4))
  := by interval_cases z <;> fin_cases s <;> cases d <;> rfl
 rcases abs_le.1 (C (locAxis (codeLoc c))).1 with ⟨l,r⟩;rw [f _ l r]
 cases ((symCoord _ p == _) || _);· rfl
 clear l r;generalize locAxis (codeLoc c)=i,locIsInv (codeLoc c)=v
 fin_cases i <;> cases v <;> ext j <;> fin_cases j <;>
  simp [axisRotPow,axisRot,symAxisRot,embSymPt,embVal_neg]
private lemma symEval_append (w₁ w₂ : List (Fin 36)) (p : ℤ × ℤ × ℤ) :
    symEval (w₁ ++ w₂) p = symEval w₁ (symEval w₂ p) :=
  List.foldr_append
private lemma realizeWord_embSym {n : ℕ} (hn : 2 ≤ n) (shMap : Fin 3 → Fin (n / 2)) (k : ℕ) (h0 :
 (shMap 0).1 = 0) (h1 : 2 ≤ k → 1 ≤ (shMap 1).1) (h2 : 3 ≤ k → (shMap 1).1 < (shMap 2).1) (w : List
 (Fin 36)) (hw : ∀ c ∈ w, (codeSh c).1 < k) {p : ℤ × ℤ × ℤ} (hp : |p.1| ≤ 4 ∧ |p.2.1| ≤ 4 ∧ |p.2.2|
 ≤ 4) (hp1 : k ≤ 2 → |p.1| ≠ 1 ∧ |p.2.1| ≠ 1 ∧ |p.2.2| ≠ 1) (hp2 : k ≤ 1 → |p.1| ≠ 2 ∧ |p.2.1| ≠ 2 ∧
 |p.2.2| ≠ 2) (hmem : embSymPt n shMap p ∈ stickerFinset n) : (realizeWord n shMap w ⟨embSymPt n
 shMap p, hmem⟩).1 = embSymPt n shMap (symEval w p) := by
 have C (l a) : c2_i k (symCoord a (symEval l p)):=by
  induction l generalizing a with
  | nil => fin_cases a <;> refine ⟨?_,fun _ => ?_,fun _ => ?_⟩ <;> simp_all [symEval,symCoord]
  | cons c l A =>
   dsimp only [symEval,List.foldr_cons,symStep];cases ((symCoord .. == _) || _);· exact A a
   have B {u} : c2_i k u → c2_i k (-u):=by simp [c2_i]
   generalize locAxis (codeLoc c)=b,locIsInv (codeLoc c)=v;fin_cases b <;> cases v <;>
    fin_cases a <;> (dsimp only [symAxisRot,symCoord];first
     | exact A 0 | exact A 1 | exact A 2 | exact B (A 0) | exact B (A 1) | exact B (A 2))
 induction w with | nil => rfl | cons c w A =>
  have e:=A fun _ h => hw _ (.tail _ h)
  set u:=realizeWord n shMap w ⟨_,hmem⟩
  have hu : embSymPt n shMap (symEval w p) ∈ stickerFinset n:=e ▸ u.2
  exact (congrArg (fun x => (realizeCode n shMap c x).1) (Subtype.ext e : u=⟨_,hu⟩)).trans
   (c2_K hn h0 h1 h2 (hw c (.head _)) (C w) hu)
private def c2_C (p : (Fin 11 × Fin 3) × (Fin 11 × Fin 3) × Fin 11 × Fin 3) : Fin 3 → Fin 11 × Fin 3
 | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
private def c2_j (c p) :=
 let m := codeLoc c; let (x, y, z) := p
 let N (v : Fin 11 × _) : Fin 11 × _ := (⟨10 - v.1.1, by omega⟩, v.2)
 if c2_q (codeSh c).1 (locSide m) (c2_C p (locAxis m)).1.1 then
  match locIsInv m, locAxis m with
  | true, 0 => (x, z, N y) | true, 1 => (N z, y, x) | true, 2 => (y, N x, z)
  | false, 0 => (x, N z, y) | false, 1 => (z, y, N x) | false, 2 => (N y, x, z)
 else p
private def ftagEval (w p) := List.foldr c2_j p w
private def mkBdryCode (a : Fin 3) (s : Bool) (u v : Fin 9) : Fin 11 × Fin 11 × Fin 11 :=
 let f := if s then 10 else 0; let x := ⟨u.1 + 1, by omega⟩; let y := ⟨v.1 + 1, by omega⟩
 match a with | 0 => (f, x, y) | 1 => (x, f, y) | 2 => (x, y, f)
private def ftagPurityCheck (w : List (Fin 36)) (skip : Fin 11 × Fin 11 × Fin 11 → Bool) : Bool :=
 (List.finRange 3).all fun a => [false, true].all fun sa => (List.finRange 9).all fun u =>
  (List.finRange 9).all fun v =>
   let c := mkBdryCode a sa u v
   skip c || (ftagEval w ((c.1, 0), (c.2.1, 1), (c.2.2, 2)) == ((c.1, 0), (c.2.1, 1), (c.2.2, 2)))
private lemma ftagPurity_fixes {n : ℕ} (hn : 2 ≤ n) (shMap : Fin 3 → Fin (n / 2)) (k : ℕ) (h0 :
 (shMap 0).1 = 0) (h1 : 2 ≤ k → 1 ≤ (shMap 1).1) (h2 : 3 ≤ k → (shMap 1).1 < (shMap 2).1) (w : List
 (Fin 36)) (hw : ∀ c ∈ w, (codeSh c).1 < k) (skip : Fin 11 × Fin 11 × Fin 11 → Bool) (hchk :
 ftagPurityCheck w skip = true) (s : Sticker n) (hns : skip (ptFCode n shMap k (s.1 0), ptFCode n
 shMap k (s.1 1), ptFCode n shMap k (s.1 2)) = false) : realizeWord n shMap w s = s := by
 set F:=ptFCode n shMap k;let R:=realizeWord n shMap
 let f i : _ × Fin 3:=(F (s.1 i),i);let t:=(f 0,f 1,f 2)
 have A:=ptFCode_spec hn shMap k h1 h2
 have hi (l) (hl : ∀ c ∈ l,(codeSh c).1 < k) (i) : (c2_C (ftagEval l t) i).1=F ((R l s).1 i) ∧
  |(R l s).1 i| = |s.1 (c2_C (ftagEval l t) i).2| := by
  induction l generalizing i with | nil => fin_cases i <;> exact ⟨rfl,rfl⟩ | cons c l E =>
   have q:=E fun _ h => hl _ (.tail _ h)
   change _=F ((realizeCode n shMap c (R l s)).1 i) ∧ |(realizeCode n shMap c (R l s)).1 i| = _
   rw [show ftagEval (c :: l) t=c2_j c (ftagEval l t) from rfl]
   dsimp only [realizeCode,qtmMove,c2_j]
   rw [sliceTurn_pow_val,(q (locAxis (codeLoc c))).1,← c2_fh hn h0 h1 h2 (hl c (.head _))]
   generalize inSliceLayer n _ _ _=h;cases h;· exact q i
   have B j : (⟨10 - (c2_C (ftagEval l t) j).1.1,by omega⟩ : Fin 11)=F (-(R l s).1 j) ∧
    |-(R l s).1 j| = _:=⟨Fin.ext (by
     dsimp;rw [(q j).1];exact (congrArg Fin.val (ptFCode_neg hn shMap k h1 h2 _)).symm),
     (abs_neg _).trans (q j).2⟩
   generalize locAxis (codeLoc c)=b,locIsInv (codeLoc c)=v;fin_cases b <;> cases v <;>
    fin_cases i <;> (
     simp only [if_true,if_false,Bool.false_eq_true,c2_C,axisRotPow,axisRot,neg_neg]
     first | exact q 0 | exact q 1 | exact q 2 | exact B 0 | exact B 1 | exact B 2)
 rcases (mem_stickerFinset_iff (by omega) s.1).1 s.2 with ⟨a,H,G⟩
 let g i : Fin 9:=⟨min 8 ((F (s.1 i)).1 - 1),by omega⟩
 have D i (h : i ≠ a) : (⟨(g i).1+1,by omega⟩ : Fin 11)=F (s.1 i):=Fin.ext (by
  have:=abs_lt.1 (G i h).1;have:=(ptFCode n shMap k (s.1 i)).2;rcases A (s.1 i) with ⟨u,v,_⟩
  change min 8 ((ptFCode ..).1 - 1)+1=(ptFCode ..).1;omega)
 have J : (if s.1 a == n then 10 else 0)=F (s.1 a):=by
  rcases eq_or_eq_neg_of_abs_eq H with h | h <;> rw [h] <;>
   [simp [F,ptFCode];simp [F,ptFCode,show -(n : ℤ) ≠ n by omega]]
 set u:=g (if a=0 then 1 else 0);set v:=g (if a=2 then 1 else 2)
 have C:=c2_2 (c2_y (c2_b.1 hchk a) (s.1 a == n)) u v;dsimp only at C
 rw [show mkBdryCode a (s.1 a == n) u v=(F (s.1 0),F (s.1 1),F (s.1 2)) by
  have q j (h : j ≠ a:=by simp):=D j h;fin_cases a <;> [exact Prod.ext J (Prod.ext (q 1) (q 2));
   exact Prod.ext (q 0) (Prod.ext J (q 2));exact Prod.ext (q 0) (Prod.ext (q 1) J)],
  hns,Bool.false_or,beq_iff_eq] at C
 ext1;ext i;rcases C ▸ hi w hw i with ⟨d,e⟩
 rcases (A (s.1 i)).2.2.2.2.2.2.2.2 with ⟨_,sp⟩
 rcases (A ((R w s).1 i)).2.2.2.2.2.2.2.2 with ⟨_,rp⟩
 have fe : (F (s.1 i)).1=(F ((R w s).1 i)).1:=by fin_cases i <;> exact congrArg Fin.val d
 have ae : |(R w s).1 i| = |s.1 i| := by fin_cases i <;> exact e
 rcases abs_eq_abs.1 ae with h | h; · exact h
 by_cases p1 : 0 < s.1 i; · linarith [rp.1 (fe ▸ sp.2 p1)]
 by_cases p2 : 0 < (R w s).1 i; · linarith [sp.1 (fe.symm ▸ rp.2 p2)]
 linarith
private def fAbs (c : Fin 11) : ℕ := if 5 ≤ c.1 then c.1 - 5 else 5 - c.1
private def isFType (m₁ m₂ : ℕ) (c : Fin 11 × Fin 11 × Fin 11) : Bool :=
 let (a, b, d) := (fAbs c.1, fAbs c.2.1, fAbs c.2.2)
 ((a == 5) && ((b == m₁ && d == m₂) || (b == m₂ && d == m₁))) ||
 ((b == 5) && ((a == m₁ && d == m₂) || (a == m₂ && d == m₁))) ||
 ((d == 5) && ((a == m₁ && b == m₂) || (a == m₂ && b == m₁)))
private def isFOblPos (c : Fin 11 × Fin 11 × Fin 11) : Bool :=
 let (a, b, d) := (fAbs c.1, fAbs c.2.1, fAbs c.2.2)
 let cyc : Bool := (a == 5 && b == 3 && d == 2) || (b == 5 && d == 3 && a == 2) || (d == 5 && a == 3
  && b == 2)
 let acyc : Bool := (a == 5 && d == 3 && b == 2) || (b == 5 && a == 3 && d == 2) || (d == 5 && b ==
  3 && a == 2)
 let negCnt : Bool := xor (xor (c.1.1 < 5) (c.2.1.1 < 5)) (c.2.2.1 < 5)
 (cyc && !negCnt) || (acyc && negCnt)
private lemma wObl_purity : ftagPurityCheck wObl isFOblPos = true := rfl
private lemma wWing_purity : ftagPurityCheck wWing (isFType 3 4) = true := rfl
private lemma wX_purity : ftagPurityCheck wX (isFType 3 3) = true := rfl
private lemma wPlus_purity : ftagPurityCheck wPlus (fun c => isFType 0 3 c || isFType 1 3 c ||
 isFType 2 3 c || isFType 3 3 c || isFType 3 4 c) = true := rfl
private lemma wMidf_purity : ftagPurityCheck wMidf (fun c => isFType 0 4 c || isFType 1 4 c ||
 isFType 2 4 c || isFType 3 4 c) = true := rfl
private lemma wMid3_purity : ftagPurityCheck wMid3 (fun c => !isFType 4 4 c) = true := rfl
private def mkShMap {n : ℕ} (hn : 2 ≤ n) (r s : Fin (n / 2)) : Fin 3 → Fin (n / 2)
 | 0 => ⟨0, by omega⟩
 | 1 => r
 | 2 => s
private noncomputable def c2_5 {I} [Finite I] (f : I → I) (h : Function.Injective f) :=
 Equiv.ofBijective f ⟨h, Finite.injective_iff_surjective.1 h⟩
private noncomputable def orbRestrHom {n k} (e : Fin k → Sticker n) (B : Function.Injective e)
 (A : ∀ g ∈ RubikGroup n, ∀ i, ∃ j, g (e i) = e j) : RubikGroup n →* Equiv.Perm (Fin k) :=
 let f (g : RubikGroup n) i := (A g.1 g.2 i).choose
 have q (g : RubikGroup n) i : g.1 (e i) = e (f g i) := (A g.1 g.2 i).choose_spec
 ⟨⟨fun g => c2_5 (f g) fun _ _ h => B (g.1.injective (by rw [q, q, h])), Equiv.ext fun _ =>
  B (q 1 _).symm⟩, fun a b => Equiv.ext fun i =>
   B ((q (a * b) i).symm.trans ((congrArg a.1 (q b i)).trans (q a _)))⟩
private def symBase : Fin 4 → ℤ × ℤ × ℤ
 | 0 => (-2, -4, -1) | 1 => (-2, -3, -4) | 2 => (-2, -4, -2) | 3 => (-2, -4, 0)
private def symOrb (tp : Fin 4) (i : Fin 24) : ℤ × ℤ × ℤ := so3Sym i (symBase tp)
private def symOrbIdx (t) (p : ℤ × ℤ × ℤ) := ((List.finRange 24).find? fun i =>
 p.1.sign != cond (i.1.testBit 1) (-1) 1 && p.2.1.sign != cond (i.1.testBit 0) (-1) 1 &&
  symOrb t i == p).getD 0
private def symOrbStep (tp : Fin 4) (c : Fin 36) (i : Fin 24) : Fin 24 := symOrbIdx tp (symStep c
 (symOrb tp i))
private def symOrbEval (tp : Fin 4) (w : List (Fin 36)) (i : Fin 24) : Fin 24 := w.foldr (symOrbStep
 tp) i
private def c2_qv (t) :=
 c2_a 36 fun c => c2_a 24 fun i => symOrb t (symOrbStep t c i) == symStep c (symOrb t i)
private lemma c2_q0 : (c2_qv 0 && c2_qv 1) = true := rfl
private lemma c2_q1 : (c2_qv 2 && c2_qv 3) = true := rfl
private lemma c2_Q (t c i) : symOrb t (symOrbStep t c i) = symStep c (symOrb t i) := by
 have h : c2_qv t=true:=by
  fin_cases t;exacts [(c2_g c2_q0).1,(c2_g c2_q0).2,(c2_g c2_q1).1,(c2_g c2_q1).2]
 exact eq_of_beq (c2_2 h c i)
private lemma symOrb_inj (tp : Fin 4) : Function.Injective (symOrb tp) := fun i j e => by
 have hc : (c2_a 24 fun k => symOrbIdx tp (symOrb tp k) == k) = true := by fin_cases tp <;> rfl
 have u : ∀ k, symOrbIdx tp (symOrb tp k) = k := fun k => eq_of_beq (c2_b.1 hc k)
 exact (u i).symm.trans ((congrArg (symOrbIdx tp) e).trans (u j))
private lemma symOrb_eval_eq (tp : Fin 4) (w : List (Fin 36)) (i : Fin 24) : symOrb tp (symOrbEval
 tp w i) = symEval w (symOrb tp i) := by
 induction w with | nil => rfl | cons c _ A => exact (c2_Q tp c _).trans (congrArg _ A)
private lemma c2_R (n A r p) : so3Pt r (embSymPt n A p) = embSymPt n A (so3Sym r p) := by
 have b (s : Bool) (j) : (if s then -embSymPt n A p j else embSymPt n A p j) =
  embVal n A (if s then -symCoord j p else symCoord j p):=by cases s <;> simp [c2_p,embVal_neg]
 ext i;fin_cases i <;> exact b (so3Sign r _) (so3Perm r _)
private lemma symOrb_bounds (tp : Fin 4) (i : Fin 24) : (∃ a : Fin 3, |symCoord a (symOrb tp i)| = 4
 ∧ ∀ b : Fin 3, b ≠ a → |symCoord b (symOrb tp i)| ≤ 3) ∧ (|(symOrb tp i).1| ≤ 4 ∧ |(symOrb tp
 i).2.1| ≤ 4 ∧ |(symOrb tp i).2.2| ≤ 4) ∧ (tp ≠ 0 → |(symOrb tp i).1| ≠ 1 ∧ |(symOrb tp i).2.1| ≠ 1
 ∧ |(symOrb tp i).2.2| ≠ 1) ∧ (tp ≠ 3 → ∀ b : Fin 3, symCoord b (symOrb tp i) ≠ 0) := by
 have h:=c2_2 (p:=fun t j => let p:=symOrb t j
  c2_e 3 (fun a => |symCoord a p| == 4 && c2_a 3 fun b => b == a || Nat.ble |symCoord b p|.toNat 3)
   && (t == 0 || c2_a 3 (|symCoord · p| != 1)) && (t == 3 || c2_a 3 (symCoord · p != 0))) rfl tp i
 simp only [c2_b,c2_v,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,Nat.ble_eq,
  Int.toNat_le,and_assoc] at h;rcases h with ⟨⟨a,u,v⟩,p,q⟩
 have m b : |symCoord b (symOrb tp i)| ≤ 4:=by rcases v b with rfl | _ <;> omega
 exact ⟨⟨a,u,fun b => (v b).resolve_left⟩,⟨m 0,m 1,m 2⟩,
  fun e => let r:=p.resolve_left e;⟨r 0,r 1,r 2⟩,q.resolve_left⟩
private def symOrbEmb {n : ℕ} (hn : 2 ≤ n) (tp : Fin 4) (hodd : tp = 3 → Odd n) (r s : Fin (n / 2))
 (_ : 1 ≤ r.1) (_ : tp = 0 → r.1 < s.1) (i : Fin 24) : Sticker n := ⟨embSymPt n (mkShMap hn r s)
 (symOrb tp i), embSymPt_mem hn _ (if h3 : tp = 3 then Or.inl (hodd h3) else Or.inr ((symOrb_bounds
 tp i).2.2.2 h3)) (symOrb_bounds tp i).1⟩
private lemma c2_w (t i a) : c2_i (if t = 0 then 3 else 2) (symCoord a (symOrb t i)) := by
 rcases (symOrb_bounds t i).2 with ⟨b,o,_⟩;fin_cases a <;> exact ⟨by simp [symCoord,b],fun h => by
  simp [symCoord,o (by rintro rfl;simp at h)],by split_ifs <;> omega⟩
private lemma symOrbEmb_inj {n : ℕ} (hn : 2 ≤ n) (tp : Fin 4) (hodd : tp = 3 → Odd n) (r s : Fin (n
 / 2)) (hr : 1 ≤ r.1) (hrs : tp = 0 → r.1 < s.1) : Function.Injective (symOrbEmb hn tp hodd r s hr
 hrs) := fun _ _ h => symOrb_inj tp (c2_1 hn (fun _ => hr)
 (fun k => hrs (by by_contra e; simp [e] at k)) (c2_w tp _) (c2_w tp _) (congrArg Subtype.val h))
private lemma c2_E {n k A} {t : Fin (n / 2)} (D : t.1 ≠ 0) (m) {p}
 (B : Odd n ∨ ∀ a, symCoord a p ≠ 0) (C : ∀ a, c2_i k (symCoord a p)) {s : Sticker n}
 (hs : s.1 = embSymPt n A p) (h1 : 2 ≤ k → t.1 ≠ (A 1).1 := by omega)
 (h2 : 3 ≤ k → t.1 ≠ (A 2).1 := by omega) : qtmMove n t m s = s := by
 ext1;simp only [qtmMove,sliceTurn_pow_val,hs];refine if_neg ?_
 rcases C (locAxis m) with ⟨b,u,v⟩;rcases abs_le.1 b;have:=t.2;have:=(A 1).2;have:=(A 2).2
 have e:=B.imp_right (· (locAxis m));simp only [inSliceLayer_depthSlice,c2_p,D,
  Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,false_and,or_false]
 generalize symCoord (locAxis m) p=x at *;interval_cases x <;> cases locSide m <;>
  (simp at u v;dsimp [embVal,depthVal];rcases e with ⟨_,rfl⟩ | _;all_goals omega)
private lemma symOrbEmb_qtm {n : ℕ} (hn : 2 ≤ n) (tp : Fin 4) (hodd : tp = 3 → Odd n) (r s : Fin (n
 / 2)) (hr : 1 ≤ r.1) (hrs : tp = 0 → r.1 < s.1) (t : Fin (n / 2)) (m : Fin 12) (i : Fin 24) :
 qtmMove n t m (symOrbEmb hn tp hodd r s hr hrs i) = if t.1 = 0 then symOrbEmb hn tp hodd r s hr hrs
 (symOrbStep tp ⟨m.1, by omega⟩ i) else if t = r then symOrbEmb hn tp hodd r s hr hrs (symOrbStep tp
 ⟨12 + m.1, by omega⟩ i) else if tp = 0 ∧ t = s then symOrbEmb hn tp hodd r s hr hrs (symOrbStep tp
 ⟨24 + m.1, by omega⟩ i) else symOrbEmb hn tp hodd r s hr hrs i := by
 let E:=symOrbEmb hn tp hodd r s hr hrs
 have B (h : 3 ≤ if tp=0 then 3 else 2) : tp=0:=by split_ifs at h <;> [assumption;omega]
 have hc (u : Fin 3) (hu : u.1 < if tp=0 then 3 else 2) (ht : t=mkShMap hn r s u) :
  qtmMove n t m (E i)=E (symOrbStep tp ⟨12*u.1+m.1,by omega⟩ i):=Subtype.ext (by
   let c : Fin 36:=⟨12*u.1+m.1,by omega⟩
   have D : codeSh c=u:=Fin.ext (by dsimp [c,codeSh];omega)
   have h:=c2_K hn rfl (fun _ => hr) (hrs ∘ B) (by rwa [D]) (c2_w tp i) (E i).2
   rwa [realizeCode,D,← ht,show codeLoc c=m from Fin.ext (by
    simp [c,codeLoc,Nat.mod_eq_of_lt m.2]),← c2_Q tp c i] at h)
 split_ifs with C tr A
 · simpa using hc 0 (by split_ifs <;> omega) (Fin.ext C)
 · exact hc 1 (by split_ifs <;> omega) tr
 · exact hc 2 (by simp [A.1]) A.2
 · exact c2_E C m (if e : tp=3 then .inl (hodd e) else .inr ((symOrb_bounds tp i).2.2.2 e))
    (c2_w tp i) rfl (fun _ => Fin.val_ne_of_ne tr) fun h => Fin.val_ne_of_ne (A ⟨B h,·⟩)
private lemma symOrbEmb_word {n : ℕ} (hn : 2 ≤ n) (tp : Fin 4) (hodd : tp = 3 → Odd n) (r s : Fin (n
 / 2)) (hr : 1 ≤ r.1) (hrs : tp = 0 → r.1 < s.1) (w : List (Fin 36)) (hw : ∀ c ∈ w, (codeSh c).1 <
 if tp = 0 then 3 else 2) (i : Fin 24) : realizeWord n (mkShMap hn r s) w (symOrbEmb hn tp hodd r s
 hr hrs i) = symOrbEmb hn tp hodd r s hr hrs (symOrbEval tp w i) := by
 have b:=(symOrb_bounds tp i).2
 exact Subtype.ext ((realizeWord_embSym hn _ _ rfl (fun _ => hr)
  (fun h => hrs (by by_contra e;simp [e] at h)) w hw b.1 (fun h => b.2.1 fun e => by simp [e] at h)
  (by split_ifs <;> omega) _).trans (congrArg _ (symOrb_eval_eq tp w i).symm))
private lemma symOrbEmb_pres {n} (A : 2 ≤ n) (t B r s C hs) : ∀ g ∈ RubikGroup n, ∀ i, ∃ j,
 g (symOrbEmb A t B r s C hs i) = symOrbEmb A t B r s C hs j :=
 let E := symOrbEmb A t B r s C hs; fun _ => c2_c (P := fun x => ∀ i, ∃ j, x (E i) = E j)
  (⟨·, rfl⟩) (fun _ _ _ => by dsimp [E]; rw [symOrbEmb_qtm]; split_ifs <;> exact ⟨_, rfl⟩)
  fun _ _ u v i => let ⟨j, a⟩ := v i; let ⟨l, b⟩ := u j; ⟨l, by simp [a, b]⟩
private noncomputable def symOrbHom {n : ℕ} (hn : 2 ≤ n) (tp : Fin 4) (hodd : tp = 3 → Odd n) (r s :
 Fin (n / 2)) (hr : 1 ≤ r.1) (hrs : tp = 0 → r.1 < s.1) : RubikGroup n →* Equiv.Perm (Fin 24) :=
 orbRestrHom (symOrbEmb hn tp hodd r s hr hrs) (symOrbEmb_inj hn tp hodd r s hr hrs) (symOrbEmb_pres
 hn tp hodd r s hr hrs)
private lemma symOrbHom_apply {n : ℕ} (hn : 2 ≤ n) (tp : Fin 4) (hodd : tp = 3 → Odd n) (r s : Fin
 (n / 2)) (hr : 1 ≤ r.1) (hrs : tp = 0 → r.1 < s.1) (g : RubikGroup n) (i : Fin 24) : g.1 (symOrbEmb
 hn tp hodd r s hr hrs i) = symOrbEmb hn tp hodd r s hr hrs (symOrbHom hn tp hodd r s hr hrs g i) :=
 (symOrbEmb_pres hn tp hodd r s hr hrs g.1 g.2 i).choose_spec
private def oblNegEmb {n : ℕ} (hn : 2 ≤ n) (r s : Fin (n / 2)) (hr : 1 ≤ r.1) (hrs : r.1 < s.1) (i :
 Fin 24) : Sticker n := rhoZ n (symOrbEmb hn 0 (by simp) r s hr (fun _ => hrs) i)
private lemma oblNegEmb_inj {n : ℕ} (hn : 2 ≤ n) (r s : Fin (n / 2)) (hr : 1 ≤ r.1) (hrs : r.1 <
 s.1) : Function.Injective (oblNegEmb hn r s hr hrs) :=
 (rhoZ n).injective.comp (symOrbEmb_inj hn 0 (by simp) r s hr fun _ => hrs)
private noncomputable def oblNegHom {n : ℕ} (hn : 2 ≤ n) (r s : Fin (n / 2)) (hr : 1 ≤ r.1) (hrs :
 r.1 < s.1) : RubikGroup n →* Equiv.Perm (Fin 24) where
 toFun g := symOrbHom hn 0 (by simp) r s hr (fun _ => hrs) ⟨rhoZ n * g.1 * (rhoZ n)⁻¹,
  rhoZ_norm_rubik hn g.2⟩
 map_one' := by
  convert (symOrbHom hn 0 (by simp) r s hr (fun _ => hrs)).map_one using 2
  ext1; simp
 map_mul' g₁ g₂ := by
  rw [← (symOrbHom hn 0 (by simp) r s hr (fun _ => hrs)).map_mul]
  congr 1; ext1; simp only [Subgroup.coe_mul]; group
private lemma oblNegHom_apply {n : ℕ} (hn : 2 ≤ n) (r s : Fin (n / 2)) (hr : 1 ≤ r.1) (hrs : r.1 <
 s.1) (g : RubikGroup n) (i : Fin 24) : g.1 (oblNegEmb hn r s hr hrs i) = oblNegEmb hn r s hr hrs
 (oblNegHom hn r s hr hrs g i) := by
 symm;simpa [oblNegEmb,oblNegHom,← symOrbHom_apply,rhoZ_inv] using
  Subtype.ext (rhoZPt_invol (g.1 (oblNegEmb hn r s hr hrs i)).1)
private lemma cubeRot_symOrbEmb {n : ℕ} (hn : 2 ≤ n) (tp : Fin 4) (hodd : tp = 3 → Odd n) (r s : Fin
 (n / 2)) (hr : 1 ≤ r.1) (hrs : tp = 0 → r.1 < s.1) (ρ : Fin 24) : ∃ π : Equiv.Perm (Fin 24), π 0 =
 ρ ∧ ∀ i : Fin 24, cubeRot n ρ (symOrbEmb hn tp hodd r s hr hrs i) = symOrbEmb hn tp hodd r s hr hrs
 (π i) :=
 ⟨Equiv.ofBijective _ (c2_H ρ), by change c2_l ρ 0 = ρ;fin_cases ρ <;> rfl, fun i =>
  Subtype.ext ((c2_R n _ ρ _).trans (congrArg _ (by
   have k u q : (symCoord · (so3Sym u q)) = so3Pt u (symCoord · q) := by ext j; fin_cases j <;> rfl
   have e := congrFun ((k ρ (symOrb tp i)).trans ((congrArg (so3Pt ρ) (k i _)).trans
    ((c2_9 ρ i _).trans (k (c2_l ρ i) _).symm)))
   exact Prod.ext (e 0) (Prod.ext (e 1) (e 2)))))⟩
private def wingSwapVal (n : ℕ) (x : ℤ) : ℤ := if x = (n : ℤ) then (n : ℤ) - 1 else if x = -(n : ℤ)
 then -((n : ℤ) - 1) else if x = (n : ℤ) - 1 then (n : ℤ) else if x = -((n : ℤ) - 1) then -(n : ℤ)
 else x
private def c2_z (z : ℤ) :=
 if z = 4 then 3 else if z = -4 then -3 else if z = 3 then 4 else if z = -3 then -4 else z
private lemma wingSwap_comm_rubik {n : ℕ} (hn : 2 ≤ n) (r : Fin (n / 2)) (hr : 1 ≤ r.1) {g :
 Equiv.Perm (Sticker n)} (hg : g ∈ RubikGroup n) (i : Fin 24) : (g ⟨fun a => wingSwapVal n
 ((symOrbEmb hn 1 (by simp) r r hr (by simp) i).1 a), by
 have bd := symOrb_bounds 1 i
 let sw (v : ℤ) : ℤ := if v = 4 then 3 else if v = -4 then -3 else if v = 3 then 4 else if v = -3
  then -4 else v
 let p := symOrb 1 i
 let q : ℤ × ℤ × ℤ := (sw p.1, sw p.2.1, sw p.2.2)
 have heq : (fun a => wingSwapVal n ((symOrbEmb hn 1 (by simp) r r hr (by simp) i).1 a)) =
   embSymPt n (mkShMap hn r r) q := by
  have hdv : 0 < depthVal n r.1 ∧ depthVal n r.1 < (n : ℤ) - 1 := by
   have := r.2; unfold depthVal; omega
  have h1 : ∀ v : ℤ, |v| ≤ 4 → |v| ≠ 1 → v ≠ 0 → wingSwapVal n (embVal n (mkShMap hn r r) v) =
    embVal n (mkShMap hn r r) (sw v) := by
   have hwv : ∀ (x : ℤ), (x=(n : ℤ) → wingSwapVal n x=(n : ℤ) - 1) ∧ (x = -(n : ℤ) →
     wingSwapVal n x = -((n : ℤ) - 1)) ∧ (x=(n : ℤ) - 1 → wingSwapVal n x=(n : ℤ)) ∧ (x = -((n
     : ℤ) - 1) → wingSwapVal n x = -(n : ℤ)) ∧ (|x| < (n : ℤ) - 1 → wingSwapVal n x=x) := fun x
     => by
    refine ⟨?_, ?_, ?_, ?_, fun h => ?_⟩
    · rintro rfl; unfold wingSwapVal; split_ifs <;> omega
    · rintro rfl; unfold wingSwapVal; split_ifs <;> omega
    · rintro rfl; unfold wingSwapVal; split_ifs <;> omega
    · rintro rfl; unfold wingSwapVal; split_ifs <;> omega
    · rw [abs_lt] at h; unfold wingSwapVal; split_ifs <;> omega
   intro v hv hv1 hv0; rw [abs_le] at hv
   have hv1' : v ≠ 1 ∧ v ≠ -1 := ⟨fun h => hv1 (by simp [h]), fun h => hv1 (by simp [h])⟩
   rcases (by omega : v = -4 ∨ v = -3 ∨ v = -2 ∨ v=2 ∨ v=3 ∨ v=4) with
    rfl | rfl | rfl | rfl | rfl | rfl
   · simpa [embVal, sw] using (hwv _).2.1 rfl
   · simpa [embVal, sw] using (hwv _).2.2.2.1 rfl
   · simpa [embVal, sw, mkShMap] using (hwv _).2.2.2.2 (by rw [abs_lt]; omega)
   · simpa [embVal, sw, mkShMap] using (hwv _).2.2.2.2 (by rw [abs_lt]; omega)
   · simpa [embVal, sw] using (hwv _).2.2.1 rfl
   · simpa [embVal, sw] using (hwv _).1 rfl
  ext a
  fin_cases a
  · exact h1 _ bd.2.1.1 (bd.2.2.1 (by simp)).1 (bd.2.2.2 (by simp) 0)
  · exact h1 _ bd.2.1.2.1 (bd.2.2.1 (by simp)).2.1 (bd.2.2.2 (by simp) 1)
  · exact h1 _ bd.2.1.2.2 (bd.2.2.1 (by simp)).2.2 (bd.2.2.2 (by simp) 2)
 rw [heq]
 have hqc : ((List.finRange 24).all fun j =>
   let u := symOrb 1 j
   let w : ℤ × ℤ × ℤ := (sw u.1, sw u.2.1, sw u.2.2)
   ((List.finRange 3).all fun b => symCoord b w != 0) &&
   ((List.finRange 3).any fun a => (|symCoord a w| == 4) && (List.finRange 3).all fun b => (b ==
    a) || Nat.ble |symCoord b w|.natAbs 3))=true :=
  rfl
 simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
  Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Nat.ble_eq] at hqc
 rcases hqc i with ⟨hnz, a, _, ha, hab⟩
 refine embSymPt_mem hn _ (Or.inr hnz) ⟨a, ha, fun b hb => ?_⟩
 have h3 : |symCoord b q|.natAbs ≤ 3 := (hab b).resolve_left hb
 omega⟩).1 =
  fun a => wingSwapVal n ((g (symOrbEmb hn 1 (by simp) r r hr (by simp) i)).1 a) := by
 let W (p : Fin 3 → ℤ) a:=wingSwapVal n (p a)
 refine c2_c (P:=fun x => ∀ u v : Sticker n,v.1=W u.1 → (x v).1=W (x u).1)
  (fun _ _ h => h) (fun t m u v hv => ?_) (fun _ _ a b _ _ h => a _ _ (b _ _ h)) hg _ _ rfl
 rw [qtmMove,sliceTurn_pow_val,sliceTurn_pow_val,hv]
 set L:=inSliceLayer n (locAxis m) (depthSlice n t (locSide m))
 rw [show L (W u.1)=L u.1 from Bool.eq_iff_iff.2
  (by have:=t.2;dsimp only [L];rw [inSliceLayer_depthSlice,inSliceLayer_depthSlice];dsimp
   [W,wingSwapVal,depthVal];split_ifs <;> simp <;> omega)];cases L u.1;· rfl
 have A x : wingSwapVal n (-x) = -wingSwapVal n x:=by unfold wingSwapVal;split_ifs <;> omega
 generalize locAxis m=a,locIsInv m=b;fin_cases a <;> cases b <;> ext j <;> fin_cases j <;>
  simp [W,axisRotPow,axisRot,A]
private lemma c2_co {n I A} (_ : 2 ≤ n) [Fintype I] [AddCommGroup A] (E : I → A → Sticker n)
 (C : ∀ {u v a b}, E u a = E v b → u = v) (D : ∀ m, ∃ (f : I → I) (d : I → A), ∑ u, d u = 0 ∧
  ∀ u a, qtmMove n ⟨0, by omega⟩ m (E u a) = E (f u) (a + d u))
 (F : ∀ t : Fin _, t.1 ≠ 0 → ∀ m u a, qtmMove n t m (E u a) = E u a) {g} (B : g ∈ RubikGroup n) :
 let T x := ∃ (p : Equiv.Perm I) (d : I → A), ∑ u, d u = 0 ∧ ∀ u a, x (E u a) = E (p u) (a + d u)
 T g := by
 intro T; exact c2_c (P := T)
  ⟨1, 0, by simp, by simp⟩ (fun t m => if h : t.1=0 then let ⟨f, d, s, a⟩ := D m
  ⟨c2_5 f fun x y e => C ((qtmMove n _ m).injective ((a x 0).trans (by
   simpa [e] using (a y (d x - d y)).symm))), d, s, fun u x => by
    rw [show t=⟨0, by omega⟩ from Fin.ext h]; exact a u x⟩
 else ⟨1, 0, by simp, by simpa using F t h m⟩) (fun _ _ ⟨p, d, s, u⟩ ⟨q, e, t, v⟩ => ⟨p*q,
  fun i => e i+d (q i), by simp [Finset.sum_add_distrib, t, Equiv.sum_comp, s],
  by simp [u, v, add_assoc]⟩) B
private lemma c2_7 {n I O u o w} (B : 2 ≤ n) (S : I → O → _) (D : ∀ a, c2_i 1 (symCoord a
 (S u o))) (hs : ∀ m : Fin 12, ∀ a b, ∃ x y, S x y = symStep ⟨m.1, by omega⟩ (S a b))
 (C : ∀ c ∈ w, (codeSh c).1 < 1) {z} (m : embSymPt n z (S u o) ∈ _) (E : (z 0).1 = 0 := by rfl) :
 ∃ a b, symEval w (S u o) = S a b ∧ (realizeWord n z w ⟨_, m⟩).1 = embSymPt n z (S a b) := by
 obtain ⟨a,b,e⟩ : ∃ a b,symEval w (S u o)=S a b:=by induction w with
  | nil => exact ⟨u,o,rfl⟩ | cons c w A =>
   have : c.1 / 12 < 1:=C c (.head _);rcases A fun _ h => C _ (.tail _ h) with ⟨a,b,e⟩
   exact let ⟨x,y,q⟩:=hs ⟨c.1,by omega⟩ a b;⟨x,y,(congrArg (symStep c) e).trans q.symm⟩
 rcases D 0,D 1,D 2 with ⟨⟨p,q,r⟩,⟨s,t,v⟩,x,y,d⟩
 exact ⟨a,b,e,e ▸ realizeWord_embSym B z 1 E (by omega) (by omega) w C ⟨p,s,x⟩
  (fun h => ⟨q h,t h,y h⟩) (fun h => ⟨r h,v h,d h⟩) m⟩
private def corSymPt (u : Fin 8) (o : Fin 3) : ℤ × ℤ × ℤ :=
 let bx : Bool := u.1 / 4 == 1
 let by' : Bool := (u.1 % 4) / 2 == 1
 let bz : Bool := u.1 % 2 == 1
 let sx : ℤ := if bx then 1 else -1
 let sy : ℤ := if by' then 1 else -1
 let sz : ℤ := if bz then 1 else -1
 let spPos : Bool := !xor (xor (!bx) (!by')) (!bz)
 let a : Fin 3 := if o.1 == 0 then 2 else if (o.1 == 1) == spPos then 0 else 1
 (sx * (if a == 0 then 4 else 3), sy * (if a == 1 then 4 else 3), sz * (if a == 2 then 4 else 3))
private def corFind (p : ℤ × ℤ × ℤ) : Fin 8 × Fin 3 := (((List.finRange 8).flatMap fun u =>
 (List.finRange 3).map fun o => (u, o)).find? fun q => corSymPt q.1 q.2 == p).getD (0, 0)
private def corValid : Bool := ((List.finRange 8).all fun u => (List.finRange 3).all fun o =>
 corFind (corSymPt u o) == (u, o)) &&
 ((List.finRange 12).all fun m =>
  let c : Fin 36 := ⟨m.1, by omega⟩
  (((List.finRange 8).all fun u =>
  let (u0, o0) := corFind (symStep c (corSymPt u 0))
  (List.finRange 3).all fun o => corSymPt u0 ⟨(o.1 + o0.1) % 3, by omega⟩ == symStep c (corSymPt u
   o)) &&
  (((List.finRange 8).map fun u => (corFind (symStep c (corSymPt u 0))).2.1).sum % 3 == 0))) &&
 ((List.finRange 24).all fun ρ => (List.finRange 8).all fun u =>
  let (u0, o0) := corFind (so3Sym ρ (corSymPt u 0))
  (List.finRange 3).all fun o => corSymPt u0 ⟨(o.1 + o0.1) % 3, by omega⟩ == so3Sym ρ (corSymPt u
   o))
private lemma corValid_true : corValid = true := rfl
private def corEmb {n : ℕ} (hn : 2 ≤ n) (u : Fin 8) (o : ZMod 3) : Sticker n :=
 let sh0 : Fin 3 → Fin (n / 2) := fun _ => ⟨0, by omega⟩
 ⟨embSymPt n sh0 (corSymPt u ⟨o.val, o.val_lt⟩), by
  refine embSymPt_mem hn sh0 (Or.inr fun b => ?_) ?_
  · generalize (⟨o.val, o.val_lt⟩ : Fin 3) = of; fin_cases u <;> fin_cases of <;>
     fin_cases b <;> simp [symCoord, corSymPt]
  · generalize (⟨o.val, o.val_lt⟩ : Fin 3) = of; fin_cases u <;> fin_cases of
    all_goals
    first
    | exact ⟨0, rfl, fun b hb => by fin_cases b <;> simp [symCoord, corSymPt] at hb ⊢⟩
    | exact ⟨1, rfl, fun b hb => by fin_cases b <;> simp [symCoord, corSymPt] at hb ⊢⟩
    | exact ⟨2, rfl, fun b hb => by fin_cases b <;> simp [symCoord, corSymPt] at hb ⊢⟩⟩
private lemma c2_t (u o a) : c2_i 1 (symCoord a (corSymPt u o)) ∧ symCoord a (corSymPt u o) ≠ 0 :=
 by fin_cases u <;> fin_cases o <;> fin_cases a <;> simp [c2_i, symCoord, corSymPt]
private lemma c2_4 (u o) : corFind (corSymPt u o) = (u, o) := by
 fin_cases u <;> fin_cases o <;> rfl
private lemma c2_cs (m : Fin 12) (u o) : let q := corFind (symStep ⟨m.1, by omega⟩ (corSymPt u 0))
 corSymPt q.1 ⟨(o.1 + q.2.1) % 3, by omega⟩ = symStep ⟨m.1, by omega⟩ (corSymPt u o) := eq_of_beq
 (c2_b.1 (c2_b.1 (c2_g (c2_b.1 (c2_g (c2_g corValid_true).1).2 m)).1 u) o)
private lemma corEmb_inj {n : ℕ} (hn : 2 ≤ n) : Function.Injective (fun q : Fin 8 × ZMod 3 => corEmb
 hn q.1 q.2) := fun ⟨u, _⟩ ⟨v, _⟩ h =>
 have e := (c2_4 u _).symm.trans (c2_1 hn (by omega) (by omega) (fun a => (c2_t u _ a).1)
  (fun a => (c2_t v _ a).1) (congrArg Subtype.val h) ▸ c2_4 v _)
 Prod.ext (Prod.mk.inj e).1 (ZMod.val_injective 3 (congrArg Fin.val (Prod.mk.inj e).2))
private lemma c2_6 (o : ZMod 3) (k : Fin 3) :
 (⟨(o + k.1).val, (o + k.1).val_lt⟩ : Fin 3) = ⟨(o.val + k.1) % 3, by omega⟩ :=
 Fin.ext (by dsimp; rw [ZMod.val_add, ZMod.val_natCast_of_lt k.2])
private lemma corEmb_rubik_cocycle {n} (A : 2 ≤ n) (g) (B : g ∈ RubikGroup n) : ∃ (p : Equiv.Perm _)
 (d : Fin 8 → ZMod 3), ∑ u, d u = 0 ∧ ∀ u o, g (corEmb A u o) = corEmb A (p u) (o + d u) :=
 c2_co A (corEmb A) (fun h => (Prod.mk.inj (corEmb_inj A h)).1) (fun m =>
  let q u := corFind (symStep ⟨m.1, by omega⟩ (corSymPt u 0))
  ⟨fun u => (q u).1, fun u => (q u).2.1, by
   rw [← Nat.cast_sum, ← ZMod.val_eq_zero, ZMod.val_natCast, Fin.sum_univ_def]
   exact eq_of_beq (c2_g (c2_b.1 (c2_g (c2_g corValid_true).1).2 m)).2,
   fun u o => Subtype.ext (by
    have r := c2_K A (k := 1) rfl (by omega) (by omega) (c := ⟨m.1, by omega⟩) (by simp [codeSh])
     (fun a => (c2_t u _ a).1) (corEmb A u o).2
    rw [realizeCode, show codeLoc ⟨m.1, by omega⟩ = m from Fin.ext (Nat.mod_eq_of_lt m.2)] at r
    exact r.trans (congrArg _ ((c2_cs m u _).symm.trans (congrArg _ (c2_6 o _).symm))))⟩)
  (fun _ h m u _ => c2_E h m (.inr fun a => (c2_t ..).2) (fun a => (c2_t ..).1) rfl) B
private noncomputable def corCubHom {n : ℕ} (hn : 2 ≤ n) : RubikGroup n →* Equiv.Perm (Fin 8) where
 toFun g := Classical.choose (corEmb_rubik_cocycle hn g.1 g.2)
 map_one' := Equiv.ext fun u => by
  have h := (Classical.choose_spec (Classical.choose_spec (corEmb_rubik_cocycle hn 1 (one_mem
   _)))).2 u 0
  exact (Prod.mk.inj (corEmb_inj hn h.symm)).1
 map_mul' g₁ g₂ := Equiv.ext fun u => by
  have h12 := (Classical.choose_spec (Classical.choose_spec (corEmb_rubik_cocycle hn (g₁ * g₂).1 (g₁
   * g₂).2))).2 u 0
  have h2 := (Classical.choose_spec (Classical.choose_spec (corEmb_rubik_cocycle hn g₂.1 g₂.2))).2 u
   0
  have h1 := (Classical.choose_spec (Classical.choose_spec (corEmb_rubik_cocycle hn g₁.1 g₁.2))).2
   (Classical.choose (corEmb_rubik_cocycle hn g₂.1 g₂.2) u) (Classical.choose (Classical.choose_spec
   (corEmb_rubik_cocycle hn g₂.1 g₂.2)) u)
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, h2, zero_add] at h12
  rw [h1] at h12; exact (Prod.mk.inj (corEmb_inj hn h12.symm)).1
private noncomputable def corTw {n : ℕ} (hn : 2 ≤ n) (g : RubikGroup n) : Fin 8 → ZMod 3 :=
 Classical.choose (Classical.choose_spec (corEmb_rubik_cocycle hn g.1 g.2))
private lemma corTw_spec {n : ℕ} (hn : 2 ≤ n) (g : RubikGroup n) : (∑ u : Fin 8, corTw hn g u = 0) ∧
 ∀ u o, g.1 (corEmb hn u o) = corEmb hn (corCubHom hn g u) (o + corTw hn g u) :=
  (corEmb_rubik_cocycle hn g.1 g.2).choose_spec.choose_spec
private lemma corEmb_word {n : ℕ} (hn : 2 ≤ n) (w : List (Fin 36)) (hw : ∀ c ∈ w, (codeSh c).1 < 1)
 (u : Fin 8) : let sh0 : Fin 3 → Fin (n / 2) := fun _ => ⟨0, by omega⟩
 let q := corFind (symEval w (corSymPt u 0))
 corCubHom hn ⟨realizeWord n sh0 w, realizeWord_mem_rubik n sh0 w⟩ u = q.1 ∧ corTw hn
  ⟨realizeWord n sh0 w, realizeWord_mem_rubik n sh0 w⟩ u = (q.2.1 : ZMod 3) := by
 intro _ q; rcases c2_7 hn corSymPt (fun a => (c2_t u 0 a).1) (fun m a b => ⟨_, _, c2_cs m a b⟩) hw
  (corEmb hn u 0).2 with ⟨a, b, e, r⟩
 simpa [q, e, c2_4] using Prod.mk.inj (corEmb_inj hn (((corTw_spec hn _).2 u 0).symm.trans
  (Subtype.ext (by simpa [corEmb, ZMod.val_natCast_of_lt b.2] using r))))
private lemma cubeRot_cor_cocycle {n : ℕ} (hn : 2 ≤ n) (ρ : Fin 24) : ∃ (π : Equiv.Perm (Fin 8)) (δ
 : Fin 8 → ZMod 3), π = Equiv.ofBijective (fun u => (corFind (so3Sym ρ (corSymPt u 0))).1) (by
 have hv := corValid_true
 simp only [corValid, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
  beq_iff_eq] at hv
 have hinj : Function.Injective fun u => (corFind (so3Sym ρ (corSymPt u 0))).1 := by
  intro a b hab
  have ha := hv.2 ρ a 0
  set da := (corFind (so3Sym ρ (corSymPt a 0))).2
  set db := (corFind (so3Sym ρ (corSymPt b 0))).2
  let k : Fin 3 := ⟨(da.1 + 3 - db.1) % 3, by omega⟩
  have hb := hv.2 ρ b k
  have hke : (⟨(k.1 + db.1) % 3, by omega⟩ : Fin 3) = ⟨(0 + da.1) % 3, by omega⟩ := by
   ext; simp [k]; omega
  have hb' : corSymPt (corFind (so3Sym ρ (corSymPt a 0))).1 ⟨(0 + da.1) % 3, by omega⟩ = so3Sym ρ
    (corSymPt b k) := by
   have e : (corFind (so3Sym ρ (corSymPt b 0))).1=(corFind (so3Sym ρ (corSymPt a 0))).1 :=
    hab.symm
   rw [← e, ← hke]; exact hb
  have heq := hb'.symm.trans ha
  have hpt : so3Pt ρ (fun i => symCoord i (corSymPt b k))=so3Pt ρ (fun i => symCoord i
    (corSymPt a 0)) := by
   ext i; fin_cases i
   · exact congrArg Prod.fst heq
   · exact congrArg (fun x => x.2.1) heq
   · exact congrArg (fun x => x.2.2) heq
  have h2 : (fun i => symCoord i (corSymPt b k))=(fun i => symCoord i (corSymPt a 0)) := by
   rw [← so3Pt_left_inv ρ (fun i => symCoord i (corSymPt b k)), hpt, so3Pt_left_inv]
  have h3 : corSymPt b k=corSymPt a 0 := Prod.ext (congrFun h2 0) (Prod.ext (congrFun h2 1)
   (congrFun h2 2))
  have h4 := hv.1.1 b k; rw [h3, hv.1.1 a 0] at h4
  exact (Prod.mk.inj h4).1
 exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩) ∧
   ∀ u o, cubeRot n ρ (corEmb hn u o)=corEmb hn (π u) (o + δ u) :=
 ⟨_, fun u => (corFind (so3Sym ρ (corSymPt u 0))).2.1, rfl, fun u o => Subtype.ext
  ((c2_R n _ ρ _).trans (congrArg _ ((eq_of_beq (c2_b.1 (c2_2 (c2_g corValid_true).2 ρ u)
   ⟨o.val, o.val_lt⟩)).symm.trans (congrArg _ (c2_6 o _).symm))))⟩
private def midSymPt (u : Fin 12) (b : Bool) : ℤ × ℤ × ℤ :=
 let (cx, cy, cz) := midCub u
 let refA : Fin 3 := if cz != 0 then 2 else 1
 let othA : Fin 3 := if cx != 0 && refA != 0 then 0 else if cy != 0 && refA != 1 then 1 else 2
 let a : Fin 3 := if b then othA else refA
 (cx * (if a == 0 then 4 else 3), cy * (if a == 1 then 4 else 3), cz * (if a == 2 then 4 else 3))
private def midFind (p : ℤ × ℤ × ℤ) : Fin 12 × Bool := (((List.finRange 12).flatMap fun u => [false,
 true].map fun b => (u, b)).find? fun q => midSymPt q.1 q.2 == p).getD (0, false)
private def midValid : Bool := ((List.finRange 12).all fun u => [false, true].all fun b => midFind
 (midSymPt u b) == (u, b)) &&
 ((List.finRange 12).all fun m =>
  let c : Fin 36 := ⟨m.1, by omega⟩
  (((List.finRange 12).all fun u =>
  let (u0, b0) := midFind (symStep c (midSymPt u false))
  [false, true].all fun b => midSymPt u0 (xor b b0) == symStep c (midSymPt u b)) &&
  (((List.finRange 12).countP fun u => (midFind (symStep c (midSymPt u false))).2) % 2 == 0))) &&
 ((List.finRange 24).all fun ρ => (List.finRange 12).all fun u =>
  let (u0, b0) := midFind (so3Sym ρ (midSymPt u false))
  [false, true].all fun b => midSymPt u0 (xor b b0) == so3Sym ρ (midSymPt u b))
private lemma midValid_true : midValid = true := rfl
private def midEmb {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (u : Fin 12) (b : Bool) : Sticker n :=
 let sh0 : Fin 3 → Fin (n / 2) := fun _ => ⟨0, by omega⟩
 ⟨embSymPt n sh0 (midSymPt u b), embSymPt_mem hn sh0 (Or.inl hodd) (by
  fin_cases u <;> cases b
  all_goals
  first
  | exact ⟨0, rfl, fun i hi => by fin_cases i <;> simp [symCoord, midSymPt, midCub] at hi ⊢⟩
  | exact ⟨1, rfl, fun i hi => by fin_cases i <;> simp [symCoord, midSymPt, midCub] at hi ⊢⟩
  | exact ⟨2, rfl, fun i hi => by fin_cases i <;> simp [symCoord, midSymPt, midCub] at hi ⊢⟩)⟩
private lemma c2_x (u b a) : c2_i 1 (symCoord a (midSymPt u b)) := by
 fin_cases u <;> cases b <;> fin_cases a <;> simp [c2_i,symCoord,midSymPt,midCub]
private lemma c2_V (u b) : midFind (midSymPt u b) = (u, b) := by
 fin_cases u <;> cases b <;> rfl
private lemma c2_ms (m : Fin 12) (u b) :
 let q := midFind (symStep ⟨m.1, by omega⟩ (midSymPt u false))
 midSymPt q.1 (xor b q.2) = symStep ⟨m.1, by omega⟩ (midSymPt u b) := eq_of_beq
 (c2_y (c2_b.1 (c2_g (c2_b.1 (c2_g (c2_g midValid_true).1).2 m)).1 u) b)
private lemma midEmb_inj {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) : Function.Injective (fun q : Fin 12 ×
 Bool => midEmb hn hodd q.1 q.2) := fun ⟨u, a⟩ ⟨v, b⟩ h => (c2_V u a).symm.trans
 (c2_1 hn (by omega) (by omega) (c2_x u a) (c2_x v b) (congrArg Subtype.val h) ▸ c2_V v b)
private lemma midEmb_rubik_cocycle {n} (C : 2 ≤ n) (D : Odd n) (g) (E : g ∈ RubikGroup n) : ∃ (p :
 Equiv.Perm _) (d : Fin 12 → Bool), Even (Finset.univ.filter (d · = true)).card ∧ ∀ u b, g (midEmb C
 D
 u b) = midEmb C D (p u) (xor b (d u)) := by
 have A (a b : ZMod 2) : (a+b != 0)=xor (a != 0) (b != 0):=by
  fin_cases a <;> fin_cases b <;> rfl
 have c {k} (p : Fin k → Bool) : (Finset.univ.filter (p ·)).card=(List.finRange k).countP p:=by
  rw [Finset.card_filter,Fin.sum_univ_def];induction List.finRange k with
  | nil => rfl | cons x _ B => cases p x <;> simp [List.countP_cons,B,add_comm]
 rcases c2_co C (fun u (a : ZMod 2) => midEmb C D u (a != 0))
  (fun h => (Prod.mk.inj (midEmb_inj C D h)).1) (fun m =>
   let q u:=midFind (symStep ⟨m.1,by omega⟩ (midSymPt u false))
   ⟨fun u => (q u).1,fun u => if (q u).2 then 1 else 0,by
    rw [Finset.sum_boole,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,c]
    exact eq_of_beq (c2_g (c2_b.1 (c2_g (c2_g midValid_true).1).2 m)).2,
    fun u a => Subtype.ext (by
     have r:=c2_K C (k:=1) rfl (by omega) (by omega) (c:=⟨m.1,by omega⟩) (by simp [codeSh])
      (c2_x u _) (midEmb C D u (a != 0)).2
     rw [realizeCode,show codeLoc ⟨m.1,by omega⟩=m from Fin.ext (Nat.mod_eq_of_lt m.2)] at r
     exact r.trans (congrArg _ ((c2_ms m u _).symm.trans
       (congrArg (midSymPt (q u).1) (by dsimp only;cases (q u).2 <;> fin_cases a <;> rfl)))))⟩)
  (fun _ h m u _ => c2_E h m (.inl D) (c2_x u _) rfl) E with ⟨p,d,s,a⟩
 refine ⟨p,(d · != 0),?_,fun u b => by have:=a u (if b then 1 else 0);rw [A] at this;cases b <;>
  exact this⟩
 rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff,← Finset.sum_boole]
 exact (Finset.sum_congr rfl fun u _ => by
  by_cases h : d u=0;· simp [h]
  rw [if_pos (bne_iff_ne.2 h)];generalize d u=x at h ⊢;fin_cases x
  exacts [(h rfl).elim,rfl]).trans s
private noncomputable def midCubHom {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) : RubikGroup n →* Equiv.Perm
 (Fin 12) where
 toFun g := Classical.choose (midEmb_rubik_cocycle hn hodd g.1 g.2)
 map_one' := Equiv.ext fun u => by
  have h := (Classical.choose_spec (Classical.choose_spec (midEmb_rubik_cocycle hn hodd 1 (one_mem
   _)))).2 u false
  exact (Prod.mk.inj (midEmb_inj hn hodd h.symm)).1
 map_mul' g₁ g₂ := Equiv.ext fun u => by
  have h12 := (Classical.choose_spec (Classical.choose_spec (midEmb_rubik_cocycle hn hodd (g₁ *
   g₂).1 (g₁ * g₂).2))).2 u false
  have h2 := (Classical.choose_spec (Classical.choose_spec (midEmb_rubik_cocycle hn hodd g₂.1
   g₂.2))).2 u false
  have h1 := (Classical.choose_spec (Classical.choose_spec (midEmb_rubik_cocycle hn hodd g₁.1
   g₁.2))).2 (Classical.choose (midEmb_rubik_cocycle hn hodd g₂.1 g₂.2) u) (Classical.choose
   (Classical.choose_spec (midEmb_rubik_cocycle hn hodd g₂.1 g₂.2)) u)
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, h2, Bool.false_xor] at h12
  rw [h1] at h12; exact (Prod.mk.inj (midEmb_inj hn hodd h12.symm)).1
private noncomputable def midFl {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (g : RubikGroup n) : Fin 12 →
 Bool := Classical.choose (Classical.choose_spec (midEmb_rubik_cocycle hn hodd g.1 g.2))
private lemma midFl_spec {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (g : RubikGroup n) : Even
 (Finset.univ.filter fun u => midFl hn hodd g u = true).card ∧ ∀ u b, g.1 (midEmb hn hodd u b) =
 midEmb hn hodd (midCubHom hn hodd g u) (xor b (midFl hn hodd g u)) := (midEmb_rubik_cocycle hn
  hodd g.1 g.2).choose_spec.choose_spec
private lemma midEmb_word {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (w : List (Fin 36)) (hw : ∀ c ∈ w,
 (codeSh c).1 < 1) (u : Fin 12) : let sh0 : Fin 3 → Fin (n / 2) := fun _ => ⟨0, by omega⟩
 let q := midFind (symEval w (midSymPt u false))
 midCubHom hn hodd ⟨realizeWord n sh0 w, realizeWord_mem_rubik n sh0 w⟩ u = q.1 ∧ midFl hn hodd
  ⟨realizeWord n sh0 w, realizeWord_mem_rubik n sh0 w⟩ u = q.2 := by
 intro z q; rcases c2_7 hn midSymPt (c2_x u false) (fun m a b => ⟨_, _, c2_ms m a b⟩) hw
  (midEmb hn hodd u false).2 with ⟨a, b, e, r⟩
 rcases Prod.mk.inj (midEmb_inj hn hodd (((midFl_spec hn hodd ⟨_, realizeWord_mem_rubik n z w⟩).2 u
  false).symm.trans (Subtype.ext r : _=midEmb hn hodd a b))) with ⟨l, k⟩
 replace k : midFl hn hodd ⟨_, realizeWord_mem_rubik n z w⟩ u=b := by
  revert k; cases midFl hn hodd ⟨_, realizeWord_mem_rubik n z w⟩ u <;> cases b <;> simp
 dsimp only [q]; rw [e, c2_V]; exact ⟨l, k⟩
private lemma cubeRot_mid_cocycle {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (ρ : Fin 24) : ∃ (π :
 Equiv.Perm (Fin 12)) (δ : Fin 12 → Bool), (∀ u, π u = (midFind (so3Sym ρ (midSymPt u false))).1) ∧
 ∀ u b, cubeRot n ρ (midEmb hn hodd u b) = midEmb hn hodd (π u) (xor b (δ u)) := by
 let q u:=midFind (so3Sym ρ (midSymPt u false))
 have a (u b) : cubeRot n ρ (midEmb hn hodd u b)=midEmb hn hodd (q u).1 (xor b (q u).2) :=
  Subtype.ext ((c2_R n _ ρ _).trans (congrArg _ (eq_of_beq (c2_y (c2_2
   (c2_g midValid_true).2 ρ u) b)).symm))
 exact ⟨c2_5 _ fun x y e => (Prod.mk.inj (midEmb_inj hn hodd ((cubeRot n ρ).injective
  ((a x false).trans (by rw [show (q x).1=(q y).1 from e,Bool.false_xor,← show xor (xor (q x).2
   (q y).2) (q y).2=(q x).2 by simp];exact (a y _).symm))))).1,
  fun u => (q u).2,fun _ => rfl,a⟩
private def covToZ (s : Bool) (v : Fin 5) : ℤ :=
 let m : ℤ := match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
 if s then m else -m
private def covPt (a : Fin 3) (sa sb sc : Bool) (vb vc : Fin 5) : ℤ × ℤ × ℤ := match a with
 | 0 => (covToZ sa 4, covToZ sb vb, covToZ sc vc) | 1 => (covToZ sb vb, covToZ sa 4, covToZ sc vc)
 | 2 => (covToZ sb vb, covToZ sc vc, covToZ sa 4)
private lemma stickerCover_spec (a : Fin 3) (sa sb sc : Bool) (vb vc : Fin 5) :
 let p := covPt a sa sb sc vb vc
 ((vb = 3 ∧ vc = 3) → ∃ u o, p = corSymPt u o) ∧
 ((vb = 0 ∧ vc = 3 ∨ vb = 3 ∧ vc = 0) → ∃ u b, p = midSymPt u b) ∧
 ((vb = 2 ∧ vc = 3 ∨ vb = 3 ∧ vc = 2) → (∃ i, p = symOrb 1 i) ∨ ∃ i, p = (let sw (z : ℤ) := if z =
  4 then 3 else if z = -4 then -3 else if z = 3 then 4 else if z = -3 then -4 else z
  (sw (symOrb 1 i).1, sw (symOrb 1 i).2.1, sw (symOrb 1 i).2.2))) ∧
 ((vb = 2 ∧ vc = 2) → ∃ i, p = symOrb 2 i) ∧
 ((vb = 0 ∧ vc = 2 ∨ vb = 2 ∧ vc = 0) → ∃ i, p = symOrb 3 i) ∧
 ((vb = 1 ∧ vc = 2 ∨ vb = 2 ∧ vc = 1) → (∃ i, p = symOrb 0 i) ∨ (∃ i, p = rhoZSym (symOrb 0 i))) :=
 by
 intro p; let B := [false, true].all; let E := c2_e 24; have u {c d P} (q : _ → Bool)
  (w : vb = c ∧ vc = d ∨ vb = d ∧ vc = c) (f : q p = true ↔ P := by simp [c2_v])
  (h : (c2_a 3 fun a => B fun x => B fun y => B fun z =>
   q (covPt a x y z c d) && q (covPt a x y z d c)) = true := by rfl) : P := by
  rcases c2_g (c2_y (c2_y (c2_y (c2_b.1 h a) sa) sb) sc), w with
   ⟨⟨l, r⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exacts [f.1 l, f.1 r]
 exact ⟨fun h => u (fun p => c2_e 8 fun i => c2_e 3 (p == corSymPt i ·)) (.inl h)
   (by simp [c2_v]),
  fun h => u (fun p => c2_e 12 fun i => p == midSymPt i false || p == midSymPt i true) h
   (by simp [c2_v, Bool.exists_bool]),
  fun h => u (fun p => E (p == symOrb 1 ·) ||
   E fun i => p == (c2_z (symOrb 1 i).1, c2_z (symOrb 1 i).2.1, c2_z (symOrb 1 i).2.2)) h
   (by dsimp only [E, c2_z]; simp [c2_v]),
  fun h => u (fun p => E (p == symOrb 2 ·)) (.inl h) (by simp [E, c2_v]),
  fun h => u (fun p => E (p == symOrb 3 ·)) h (by simp [E, c2_v]),
  fun h => u (fun p => E (p == symOrb 0 ·) || E fun i => p == rhoZSym (symOrb 0 i)) h
   (by simp [E, c2_v])⟩
private lemma rubik_eq_one_of_orbits {n : ℕ} (hn : 2 ≤ n) (g : RubikGroup n) (hcor : corCubHom hn g
 = 1) (htw : corTw hn g = 0) (hmid : ∀ hodd : Odd n, midCubHom hn hodd g = 1 ∧ midFl hn hodd g = fun
 _ => false) (hwp : ∀ (r : Fin (n / 2)) (hr : 1 ≤ r.1), symOrbHom hn 1 (by simp) r r hr (by simp) g
 = 1) (hx : ∀ (r : Fin (n / 2)) (hr : 1 ≤ r.1), symOrbHom hn 2 (by simp) r r hr (by simp) g = 1) (hp
 : ∀ (hodd : Odd n) (r : Fin (n / 2)) (hr : 1 ≤ r.1), symOrbHom hn 3 (fun _ => hodd) r r hr (by
 simp) g = 1) (hop : ∀ (r s : Fin (n / 2)) (hr : 1 ≤ r.1) (hrs : r.1 < s.1), symOrbHom hn 0 (by
 simp) r s hr (fun _ => hrs) g = 1) (hom : ∀ (r s : Fin (n / 2)) (hr : 1 ≤ r.1) (hrs : r.1 < s.1),
 oblNegHom hn r s hr hrs g = 1) : g = 1 := by
 ext1;ext st : 1;rcases Finset.mem_image.1 st.2 with ⟨⟨a,D,F,H⟩,_,mk⟩
 let z : Fin (n / 2):=⟨0,by omega⟩;let C:=stickerCover_spec a D;let K:=mkShMap hn
 let M r s:=embSymPt n (K r s);let V r s x u:=embVal n (K r s) (covToZ x u)
 have G : M z z=embSymPt n fun _ => z :=
  congrArg (embSymPt n) (funext fun i => by fin_cases i <;> rfl)
 let P r s x y u v (c : Bool):=st.1=M r s (covPt a D x y (cond c u v) (cond c v u))
 have B {r s x y u v} (hu : sliceCoord n F.1=V r s x u) (hv : sliceCoord n H.1=V r s y v) :
   st.1=M r s (covPt a D x y u v):=funext fun i => by
  rw [← mk];fin_cases a <;> fin_cases i <;> first | exact hu | exact hv |
   (cases D <;> simp [mkStickerPoint,M,embSymPt,covPt,covToZ,embVal])
 have Q (k : Fin n):=(Decidable.em _).imp_right (depthSlice_surj k)
 have A {r d k} (e : depthSlice n r d=k) s : let c:=sliceCoord n k.1
  (r.1=0 → c=V s s d 3) ∧ c=V r s d 2 ∧ c=V s r d 1:=by
  subst e;refine ⟨fun p => ?_, ?_, ?_⟩
  · cases d <;> simp [V,K,mkShMap,sliceCoord_depthSlice,covToZ,embVal,depthVal,p]
  · cases d <;> simp [V,K,mkShMap,sliceCoord_depthSlice,covToZ,embVal,depthVal]
  · cases d <;> simp [V,K,mkShMap,sliceCoord_depthSlice,covToZ,embVal,depthVal]
 have O {r d k} (e : depthSlice n r d=k) : sliceCoord n k.1=V r r d (if r.1=0 then 3 else 2)
  := by
  split_ifs with p;exacts [(A e r).1 p,(A e r).2.1]
 have E {t o r s hr hs p} (h : ∃ i,p=symOrb t i) (e : st.1=M r s p)
  (q : symOrbHom hn t o r s hr hs g=1) : g.1 st=st:=let ⟨i,w⟩:=h
  by rw [show st=symOrbEmb hn t o r s hr hs i from
    Subtype.ext (e.trans (congrArg (M r s) w)),symOrbHom_apply,q];rfl
 have J {r : Fin (n / 2)} (hr : 1 ≤ r.1) {x y} (c) (e : P r r x y 2 3 c) : g.1 st=st :=
  ((C ..).2.2.1 (by cases c <;> simp)).elim (E · e (hwp r hr)) fun ⟨i,p⟩ => by
   have q : st.1=(wingSwapVal n <| (symOrbEmb hn 1 (by simp) r r hr (by simp) i).1 ·):=by
    funext b;have:=r.2;rcases abs_le.1 (c2_w 1 i b).1;have:=(c2_w 1 i b).2.1 le_rfl
    have:=(symOrb_bounds 1 i).2.2.2 (by simp) b;rw [e,p];dsimp only [M,symOrbEmb];rw [c2_p,c2_p,
     show symCoord b _=c2_z (symCoord b _) by fin_cases b <;> rfl];generalize symCoord b _=v
     at *;interval_cases v <;> (dsimp [embVal,K,mkShMap,wingSwapVal,depthVal,c2_z];split_ifs <;>
      omega)
   refine Subtype.ext (((congrArg (fun x : Sticker n => (g.1 x).1) (Subtype.ext q)).trans
     (wingSwap_comm_rubik hn r hr g.2 i)).trans ?_)
   rw [symOrbHom_apply,hwp r hr,Equiv.Perm.one_apply, ← q]
 have N {r s} (hr : 1 ≤ r.1) (hs : r.1 < s.1) {x y} (c) (e : P r s x y 1 2 c) : g.1 st=st :=
  ((C ..).2.2.2.2.2 (by cases c <;> simp)).elim (E · e (hop r s hr hs)) fun ⟨i,p⟩ => by
   rw [show st=oblNegEmb hn r s hr hs i from Subtype.ext (by
     rw [e,p];ext j;fin_cases j
     · rfl
     · rfl
     · exact embVal_neg n (K r s) (symOrb 0 i).2.2),oblNegHom_apply,hom r s hr hs];rfl
 have L (o : Odd n) (r : Fin (n / 2)) {x y} (c)
  (e : P r r x y 0 (if r.1=0 then 3 else 2) c) : g.1 st=st:=by
  let v0 : Fin 5:=if r.1=0 then 3 else 2
  by_cases h : r.1=0
  · rcases (C x y (cond c 0 v0) (cond c v0 0)).2.1 (by cases c <;> simp [v0,h]) with ⟨i,b,p⟩
    rw [show st=midEmb hn o i b from Subtype.ext
      (by rw [e,p,show r=z from Fin.ext h,G];rfl),
      (midFl_spec hn o g).2,(hmid o).1,(hmid o).2];simp
  · exact E ((C x y (cond c 0 v0) (cond c v0 0)).2.2.2.2.1 (by cases c <;> simp [v0,h]))
      e (hp o r (by omega))
 rcases Q F with S | ⟨r,x,hu⟩ <;> rcases Q H with R | ⟨s,y,hv⟩
 · obtain ⟨d,hd⟩ : ∃ d,n=2*d+1:=⟨F.1,S.symm⟩;subst hd
   have hdlt : d < 2*d+1:=by omega
   have hF : F=⟨d,hdlt⟩:=Fin.ext (by dsimp only;omega)
   have hH : H=⟨d,hdlt⟩:=Fin.ext (by dsimp only;omega)
   rw [show st=c2_o d a D from Subtype.ext (mk.symm.trans
     (show mkStickerPoint (2*d+1) (a,D,F,H)=(c2_o d a D).1 by rw [hF,hH];rfl))]
   exact rubik_fixes_faceCenter d g.2 a D
 · exact L ⟨F.1,by omega⟩ s true (B (x:=false) (sliceCoord_eq_zero_iff.2 S) (O hv))
 · exact L ⟨H.1,by omega⟩ r false (B (y:=false) (O hu) (sliceCoord_eq_zero_iff.2 R))
 · by_cases u : r.1=0 <;> by_cases v : s.1=0
   · rcases (C x y 3 3).1 ⟨rfl,rfl⟩ with ⟨i,o,e⟩
     rw [show st=corEmb hn i (o.1 : ZMod 3) from Subtype.ext (by
       rw [B ((A hu z).1 u) ((A hv z).1 v),e,G];dsimp only [corEmb];congr 2
       exact Fin.ext (ZMod.val_natCast_of_lt o.2).symm),
       (corTw_spec hn g).2,hcor,htw];simp
   · exact J (by omega) false (B ((A hu s).1 u) (A hv s).2.1)
   · exact J (by omega) true (B (A hu r).2.1 ((A hv r).1 v))
   · rcases lt_trichotomy r.1 s.1 with h | h | h
     · exact N (by omega) h false (B (A hu s).2.1 (A hv r).2.2)
     · cases Fin.ext h;exact E ((C ..).2.2.2.1 ⟨rfl,rfl⟩) (B (A hu r).2.1 (A hv r).2.1)
        (hx r (by omega))
     · exact N (by omega) h true (B (A hu s).2.2 (A hv r).2.1)
private def isOddPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Bool := Equiv.Perm.sign σ == -1
private lemma isOddPerm_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) : isOddPerm (σ * τ) = xor (isOddPerm
 σ) (isOddPerm τ) := by
 rcases Int.units_eq_one_or σ.sign,Int.units_eq_one_or τ.sign with ⟨_ | _,_ | _⟩ <;>
  simp [isOddPerm, *]
private lemma mem_alt_iff_isOdd_false {k : ℕ} (σ : Equiv.Perm (Fin k)) : σ ∈ alternatingGroup (Fin
 k) ↔ isOddPerm σ = false := by
 cases Int.units_eq_one_or σ.sign <;> simp [Equiv.Perm.mem_alternatingGroup,isOddPerm, *]
private def listOdd {k : ℕ} (fn : Fin k → Fin k) : Bool := (((List.finRange k).flatMap fun i =>
 (List.finRange k).filter fun j => i < j && fn j < fn i).length % 2) == 1
private lemma isOddPerm_eq_listOdd {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    isOddPerm σ = listOdd σ := by
  have hsign : Equiv.Perm.sign σ =
      (-1 : ℤˣ) ^ ((Finset.univ : Finset (Fin k × Fin k)).filter
        fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card:=by
    have hse : Equiv.Perm.sign σ = Equiv.Perm.signAux σ :=
      Quot.inductionOn
        (motive:=fun s : Multiset (Fin k) =>
          ∀ h : ∀ x,x ∈ s,Equiv.Perm.signAux3 σ h=Equiv.Perm.signAux σ)
        Finset.univ.val (fun l h => by
          dsimp only [Equiv.Perm.signAux3]
          exact (Equiv.Perm.signAux_eq_signAux2 l σ (Equiv.refl _)
            fun x _ => Multiset.mem_coe.mp (h x)).symm)
        Finset.mem_univ
    rw [hse,Equiv.Perm.signAux,Finset.prod_ite,
      Finset.prod_const_one,mul_one,Finset.prod_const]
    congr 1
    refine Finset.card_bij (fun x _ => (x.2,x.1))
      (fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hm,hle⟩
        have hlt : x.2 < x.1:=Equiv.Perm.mem_finPairsLT.mp hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,
          lt_of_le_of_ne hle fun h => (ne_of_gt hlt) (σ.injective h)⟩)
      (fun ⟨_,_⟩ _ ⟨_,_⟩ _ h => by rcases Prod.mk.inj h with ⟨rfl,rfl⟩;rfl)
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨_,h1,h2⟩
        exact ⟨⟨p.2,p.1⟩,Finset.mem_filter.mpr ⟨Equiv.Perm.mem_finPairsLT.mpr h1,le_of_lt h2⟩,
          rfl⟩)
  unfold isOddPerm listOdd
  have hce : ((Finset.univ : Finset (Fin k × Fin k)).filter
      fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card =
      ((List.finRange k).flatMap fun i =>
        (List.finRange k).filter fun j => i < j && σ j < σ i).length:=by
    have hbij : ((Finset.univ : Finset (Fin k × Fin k)).filter
        fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card =
        ∑ i : Fin k,(Finset.univ.filter fun j : Fin k => i < j ∧ σ j < σ i).card:=by
      simp_rw [Finset.card_filter];rw [Fintype.sum_prod_type]
    rw [hbij,List.length_flatMap]
    have hl : ∀ i : Fin k,(Finset.univ.filter fun j : Fin k => i < j ∧ σ j < σ i).card =
        ((List.finRange k).filter fun j => i < j && σ j < σ i).length:=fun i => by
      rw [Finset.card_filter]
      have : ∀ l : List (Fin k),
          (l.filter fun j => i < j && σ j < σ i).length =
            (l.map fun j => if i < j ∧ σ j < σ i then 1 else 0).sum:=fun l => by
        induction l with
        | nil => rfl
        | cons a l ih =>
          by_cases h : i < a ∧ σ a < σ i <;>
            simp [h,ih,Nat.add_comm]
      rw [this];rfl
    have : ∑ i : Fin k,((List.finRange k).filter fun j => i < j && σ j < σ i).length =
        ((List.finRange k).map fun i =>
          ((List.finRange k).filter fun j => i < j && σ j < σ i).length).sum:=rfl
    simp_rw [hl];exact this
  rw [hsign,hce]
  rcases Nat.mod_two_eq_zero_or_one (((List.finRange k).flatMap fun i =>
    (List.finRange k).filter fun j => i < j && σ j < σ i).length) with h0 | h1
  · rw [(Nat.even_iff.mpr h0).neg_one_pow,h0];simp
  · rw [(Nat.odd_iff.mpr h1).neg_one_pow,h1];simp
private def fastOdd {k : ℕ} (σ : Fin k → Fin k) : Bool :=
 let rec go : List (Fin k) → Bool → Bool
  | [], b => b
  | x :: xs, b => if xs.foldl (fun acc y => if y < x then !acc else acc) b then go xs true else go
   xs false
 go ((List.finRange k).map σ) false
private lemma listOdd_eq_fastOdd {k : ℕ} (σ : Fin k → Fin k) : listOdd σ = fastOdd σ := by
 open List in
 let A n:=n % 2 == 1
 have M a b : A (a+b)=xor (A a) (A b):=Bool.eq_iff_iff.2 (by simp [A];omega)
 have C x l b : foldl (fun a (y : Fin k) => if y < x then !a else a) b l =
  xor b (A (l.filter (· < x)).length):=by induction l generalizing b with
  | nil => simp [A] | cons y _ B => by_cases h : y < x <;> simp [h,B,A,M]
 have D {l : List _} (p : l.Pairwise (· < ·)) b : fastOdd.go (l.map σ) b =
  xor b (A (l.flatMap fun i => l.filter fun j => i < j && σ j < σ i).length):=by
  induction p generalizing b with | nil => simp [fastOdd.go,A] | @cons a l hl _ B =>
   rw [map_cons,fastOdd.go,flatMap_cons,length_append,M,
    ← Bool.xor_assoc,filter_cons_of_neg (by simp),show (l.filter _).length =
     ((l.map σ).filter (· < σ a)).length by
      rw [filter_map,length_map]
      exact congrArg length (filter_congr fun _ h => by simp [hl _ h]),
     ← C,flatMap_congr fun i h => filter_cons_of_neg
       (by simp [(hl _ h).not_gt])]
   cases foldl _ b (l.map σ) <;> simp [B]
 simpa [listOdd,fastOdd] using (D (pairwise_lt_finRange k) false).symm
private def parityCheck : Bool := (List.finRange 12).all fun m =>
 let c0 : Fin 36 := ⟨m.1, by omega⟩
 let c1 : Fin 36 := ⟨12 + m.1, by omega⟩
 let c2 : Fin 36 := ⟨24 + m.1, by omega⟩
 (fastOdd (fun u : Fin 8 => (corFind (symStep c0 (corSymPt u 0))).1) == true) &&
 (fastOdd (fun u : Fin 12 => (midFind (symStep c0 (midSymPt u false))).1) == true) &&
 (fastOdd (symOrbStep 1 c0) == false) && (fastOdd (symOrbStep 1 c1) == true) &&
 (fastOdd (symOrbStep 2 c0) == true) && (fastOdd (symOrbStep 2 c1) == false) &&
 (fastOdd (symOrbStep 3 c0) == true) && (fastOdd (symOrbStep 3 c1) == true) &&
 (fastOdd (symOrbStep 0 c0) == true) && (fastOdd (symOrbStep 0 c1) == true) &&
 (fastOdd (symOrbStep 0 c2) == true)
private lemma parityCheck_true : parityCheck = true := c2_b.2 fun i => by fin_cases i <;> rfl
private noncomputable def parVec {n : ℕ} (hn : 2 ≤ n) (g : RubikGroup n) (r : Fin (n / 2)) : Bool :=
 if hr : r.1 = 0 then isOddPerm (corCubHom hn g) else isOddPerm (symOrbHom hn 1 (by simp) r r (by
 omega) (by simp) g)
private lemma parVec_one {n : ℕ} (hn : 2 ≤ n) : parVec hn 1 = fun _ => false := by
 ext;unfold parVec;split_ifs <;> simp [isOddPerm]
private lemma parVec_mul {n : ℕ} (hn : 2 ≤ n) (g₁ g₂ : RubikGroup n) (r : Fin (n / 2)) : parVec hn
 (g₁ * g₂) r = xor (parVec hn g₁ r) (parVec hn g₂ r) := by
 unfold parVec;split_ifs <;> simp [map_mul,isOddPerm_mul]
private lemma c2_F {k} (g : Equiv.Perm (Fin k)) (f) (h : ∀ i, g i = f i) :
 isOddPerm g = fastOdd f :=
 (isOddPerm_eq_listOdd g).trans ((congrArg _ (funext h)).trans (listOdd_eq_fastOdd f))
private lemma c2_sd {n} (A : 2 ≤ n) (B C r s D hs t m) : isOddPerm (symOrbHom A B C r s D hs
 ⟨qtmMove n t m, qtmMove_mem_rubik n t m⟩) = if t.1 = 0 then B != 1 else if t = r then B != 2 else B
 == 0 && t == s := by
 have p:=c2_b.1 parityCheck_true m;simp only [Bool.and_eq_true,beq_iff_eq] at p
 let E:=symOrbEmb A B C r s D hs
 have f k (h : ∀ i,qtmMove n t m (E i)=E (k i)):=c2_F _ k fun i => symOrbEmb_inj
  A B C r s D hs ((symOrbHom_apply A B C r s D hs ⟨_,qtmMove_mem_rubik n t m⟩ i).symm.trans (h i))
 have g {c} (h : ∀ i,_=symOrbEmb A B C r s D hs (symOrbStep B c i)):=f _ h
 have e:=symOrbEmb_qtm A B C r s D hs t m;split_ifs with a b
 · rw [g fun i => by dsimp only [E];rw [e,if_pos a]];fin_cases B <;> simp [p]
 · rw [g fun i => by dsimp only [E];rw [e,if_neg a,if_pos b]];fin_cases B <;> simp [p]
 · if c : B=0 ∧ t=s then
    rw [g fun i => by dsimp only [E];rw [e,if_neg a,if_neg b,if_pos c]];simp [c,p]
   else
    clear p
    have h1 : isOddPerm (symOrbHom A B C r s D hs ⟨qtmMove n t m,qtmMove_mem_rubik n t m⟩) =
      false:=by
     rw [f id fun i => by dsimp only [E];rw [e,if_neg a,if_neg b,if_neg c];rfl,
      ← c2_F (1 : Equiv.Perm (Fin 24)) id fun _ => rfl];simp [isOddPerm]
    rw [h1];by_cases h : B=0
    · have hts : t ≠ s:=fun et => c ⟨h,et⟩;simp [h,hts]
    · simp [h]
private lemma c2_cq {n} (A : 2 ≤ n) (t : Fin (n / 2)) (m) :
 let q : RubikGroup n := ⟨qtmMove n t m, qtmMove_mem_rubik n t m⟩
 isOddPerm (corCubHom A q) = (t.1 == 0) ∧ ∀ o, isOddPerm (midCubHom A o q) = (t.1 == 0) := by
 intro q; if h : t.1=0 then
  have p := c2_b.1 parityCheck_true m; simp only [Bool.and_eq_true, beq_iff_eq] at p
  let c : Fin 36 := ⟨m.1, by omega⟩; have k : ∀ x ∈ [c], (codeSh x).1 < 1 := by simp [c, codeSh]
  rw [show q=⟨_, realizeWord_mem_rubik n (fun _ => ⟨0, by omega⟩) [c]⟩ from Subtype.ext (by
   simp [q, realizeWord, realizeCode, show t=⟨0, by omega⟩ from Fin.ext h,
    show codeLoc c=m from Fin.ext (Nat.mod_eq_of_lt m.2)])]
  exact ⟨(c2_F _ _ fun u => (corEmb_word A _ k u).1).trans (by dsimp [c, symEval]; simp [p, h]),
   fun o => (c2_F _ _ fun u => (midEmb_word A o _ k u).1).trans (by dsimp [c, symEval]; simp [p,
   h])⟩
 else simp only [beq_false_of_ne h]; exact ⟨c2_F _ id fun u => (Prod.mk.inj (corEmb_inj A
  (((corTw_spec A q).2 u 0).symm.trans (c2_E h m (.inr fun _ => (c2_t ..).2)
   (fun _ => (c2_t ..).1) rfl)))).1, fun o => c2_F _ id fun u => (Prod.mk.inj (midEmb_inj A o
  (((midFl_spec A o q).2 u false).symm.trans (c2_E h m (.inl o) (c2_x u _) rfl)))).1⟩
private lemma parVec_qtm {n : ℕ} (hn : 2 ≤ n) (t : Fin (n / 2)) (m : Fin 12) : parVec hn ⟨qtmMove n
 t m, qtmMove_mem_rubik n t m⟩ = fun r => if r = t then true else false := by
 ext r;unfold parVec;by_cases h : r.1=0
 · rw [dif_pos h,(c2_cq hn t m).1];by_cases e : t.1=0 <;>
   [simp [Fin.ext_iff,h,e];simp [Fin.ext_iff,h,e,Ne.symm e]]
 · rw [dif_neg h,c2_sd hn];split_ifs <;> first | rfl | (subst_vars;simp_all)
private lemma c2_T {n} {u v : RubikGroup n → Bool} (B : ∀ a b, u (a * b) = xor (u a) (u b)) (C : ∀ a
 b, v (a * b) = xor (v a) (v b)) (A : ∀ t m, u ⟨_, qtmMove_mem_rubik n t m⟩ = v ⟨_,
 qtmMove_mem_rubik n t m⟩) (g) : u g = v g := (c2_c (P := fun x => ∃ h, u ⟨x, h⟩ = v ⟨x, h⟩)
  ⟨one_mem _, by
   change u 1 = v 1; have h1 := B 1 1; have h2 := C 1 1; rw [one_mul] at h1 h2
   revert h1 h2; cases u 1 <;> cases v 1 <;> simp⟩
  (fun t m => ⟨_, A t m⟩)
  (fun x y ⟨a, c⟩ ⟨b, d⟩ => ⟨mul_mem a b, by
   change u (⟨x, a⟩ * ⟨y, b⟩) = v (⟨x, a⟩ * ⟨y, b⟩); rw [B, C, c, d]⟩) g.2).2
private lemma all_orbits_even_of_parVec {n : ℕ} (hn : 2 ≤ n) (g : RubikGroup n) (hpar : parVec hn g
 = fun _ => false) : corCubHom hn g ∈ alternatingGroup (Fin 8) ∧ (∀ hodd : Odd n, midCubHom hn hodd
 g ∈ alternatingGroup (Fin 12)) ∧ (∀ (r : Fin (n / 2)) (hr : 1 ≤ r.1), symOrbHom hn 1 (by simp) r r
 hr (by simp) g ∈ alternatingGroup (Fin 24) ∧ symOrbHom hn 2 (by simp) r r hr (by simp) g ∈
 alternatingGroup (Fin 24) ∧ (∀ hodd : Odd n, symOrbHom hn 3 (fun _ => hodd) r r hr (by simp) g ∈
 alternatingGroup (Fin 24))) ∧ (∀ (r s : Fin (n / 2)) (hr : 1 ≤ r.1) (hrs : r.1 < s.1), symOrbHom hn
 0 (by simp) r s hr (fun _ => hrs) g ∈ alternatingGroup (Fin 24) ∧ oblNegHom hn r s hr hrs g ∈
 alternatingGroup (Fin 24)) := by
 open Bool in
 let z : Fin (n / 2):=⟨0,by omega⟩;let P:=parVec hn
 have B (q : Fin (n / 2)) : z=q ↔ q.1=0:=⟨(· ▸ rfl),(Fin.ext ·.symm)⟩
 have H {k} (f : RubikGroup n →* Equiv.Perm (Fin k)) a b :
   isOddPerm (f (a*b))=xor (isOddPerm (f a)) (isOddPerm (f b)):=by
  rw [map_mul,isOddPerm_mul]
 have A {k} {x : Equiv.Perm (Fin k)}:=(mem_alt_iff_isOdd_false x).2
 have S t r s (hr : 1 ≤ r.1) {x} (hx : P x=fun _ => false) (ho : t=3 → Odd n:=by simp)
  (hs : t=0 → r.1 < s.1:=by simp) (ht : t ≠ 1:=by simp) :
  symOrbHom hn t ho r s hr hs x ∈ alternatingGroup _:=A
  ((c2_T (u:=fun y => isOddPerm (symOrbHom hn t ho r s hr hs y))
    (H (symOrbHom hn t ho r s hr hs))
    (v:=fun y => xor (xor (P y z) ((t != 2) && P y r)) ((t == 0) && P y s))
   (fun a b => by
    have X u v w y : xor (xor u v) (xor w y)=xor (xor u w) (xor v y):=by
     cases u <;> cases v <;> cases w <;> cases y <;> rfl
    dsimp only [P];simp only [parVec_mul,and_xor_distrib_left]
    rw [X (parVec hn a z),X]) (fun q m => by
    have hsd:=c2_sd hn t ho r s hr hs q m
    dsimp only [P];rw [hsd,parVec_qtm]
    have hzr : z ≠ r:=fun e => by have:=congrArg Fin.val e;dsimp only [z] at this;omega
    fin_cases t
    · have hrs : r.1 < s.1:=hs rfl
      have hzs : z ≠ s:=fun e => by have:=congrArg Fin.val e;dsimp only [z] at this;omega
      have hrs' : r ≠ s:=fun e => by have:=congrArg Fin.val e;omega
      by_cases h0 : q.1=0
      · have hqz : z=q:=(B q).2 h0;subst hqz;simp [h0,hzr.symm,hzs.symm]
      · have hqz : z ≠ q:=mt (B q).1 h0
        by_cases hqr : q=r
        · subst hqr;simp [h0,hqz,hrs'.symm]
        · by_cases hqs : q=s
          · subst hqs;simp [h0,hqz,Ne.symm hqr]
          · simp [h0,hqz,hqr,Ne.symm hqr,hqs,Ne.symm hqs]
    · exact absurd rfl ht
    · by_cases h0 : q.1=0
      · simp [h0,(B q).2 h0]
      · simp [h0,mt (B q).1 h0]
    · by_cases h0 : q.1=0
      · have hqz : z=q:=(B q).2 h0;subst hqz;simp [h0,hzr.symm]
      · have hqz : z ≠ q:=mt (B q).1 h0
        by_cases hqr : q=r
        · subst hqr;simp [h0,hqz]
        · simp [h0,hqz,hqr,Ne.symm hqr])
   x).trans (by simp [P,hx]))
 have C : P ⟨_,rhoZ_norm_rubik hn g.2⟩=fun _ => false:=(funext fun r =>
  c2_T (u:=fun x => P ⟨_,rhoZ_norm_rubik hn x.2⟩ r) (v:=fun x => P x r)
   (fun a b => by
     dsimp only [P];rw [← parVec_mul];congr 1;ext1
     simp only [Subgroup.coe_mul,mul_assoc,inv_mul_cancel_left])
  (parVec_mul hn · · r) (fun t m => by
    dsimp only [P]
    rw [show (⟨_,rhoZ_norm_rubik hn (qtmMove_mem_rubik n t m)⟩ : RubikGroup n) =
      ⟨qtmMove n t (rhoZLoc m),qtmMove_mem_rubik n t _⟩ from Subtype.ext (rhoZ_conj_qtm n t m),
      parVec_qtm,parVec_qtm]) g).trans hpar
 exact ⟨A (by simpa [parVec,z] using congrFun hpar z),fun o => A
  ((c2_T (u:=fun y => isOddPerm (midCubHom hn o y)) (H (midCubHom hn o))
    (v:=fun y => P y z) (parVec_mul hn · · z) (fun t m => by
      dsimp only [P]
      by_cases h : t.1=0 <;> simp [(c2_cq hn t m).2 o,parVec_qtm,B,h]) g).trans
   (congrFun hpar z)),
  fun r hr => ⟨A (by simpa [parVec,show r.1 ≠ 0 by omega] using congrFun hpar r),
   S 2 r r hr hpar,fun o => S 3 r r hr hpar (fun _ => o)⟩,
  fun r s hr hs => ⟨S 0 r s hr hpar (hs:=fun _ => hs),S 0 r s hr C (hs:=fun _ => hs)⟩⟩
private noncomputable def qtmUnnormDir (n : ℕ) (Gf : Finset (Equiv.Perm (Sticker n)))
 (f : Equiv.Perm (Sticker n) → ℝ) : ℝ :=
 (2 : ℝ)⁻¹ * ∑ r : Fin (n / 2), ∑ m : Fin 12, edgeSqSum n Gf f (qtmMove n r m)
private lemma qtmUnnormDir_nonneg (n : ℕ) (Gf : Finset (Equiv.Perm (Sticker n))) (f : Equiv.Perm
 (Sticker n) → ℝ) : 0 ≤ qtmUnnormDir n Gf f :=
 mul_nonneg (by positivity) <| Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
  Finset.sum_nonneg fun _ _ => sq_nonneg _
private noncomputable def cosetEnt {n : ℕ} (Kf : Finset (Equiv.Perm (Sticker n)))
 (f : Equiv.Perm (Sticker n) → ℝ) (g : Equiv.Perm (Sticker n)) : ℝ :=
 (Kf.card : ℝ)⁻¹ * ∑ k ∈ Kf, f (g * k) ^ 2 *
  Real.log (f (g * k) ^ 2 / ((Kf.card : ℝ)⁻¹ * ∑ k' ∈ Kf, f (g * k') ^ 2))
private def ChainProp (n : ℕ) (K : Subgroup (Equiv.Perm (Sticker n))) (c : ℕ) (L : ℝ) : Prop :=
 K ≤ RubikGroup n ∧ (∀ g ∈ RubikGroup n, ∀ k ∈ K, g⁻¹ * k * g ∈ K) ∧ Nat.card K = c ∧ 0 < c ∧
 0 ≤ L ∧ ∀ (Gf : Finset (Equiv.Perm (Sticker n))) (_ : ∀ g, g ∈ Gf ↔ g ∈ RubikGroup n) (Kf : Finset
  (Equiv.Perm (Sticker n))) (_ : ∀ k, k ∈ Kf ↔ k ∈ K) (f : Equiv.Perm (Sticker n) → ℝ), ((∀ g ∈
  RubikGroup n, ∑ k ∈ Kf, f (g * k) = 0) → ∑ g ∈ Gf, f g ^ 2 ≤ 276 * qtmUnnormDir n Gf f) ∧ (∑ g ∈
  Gf, cosetEnt Kf f g ≤ L * qtmUnnormDir n Gf f)
private lemma c3_fb {a b} [DecidableEq b] (I : Finset a) (Q : Finset b) (p : a → b) (hm
 : ∀ x ∈ I, p x ∈ Q) (c : ℕ) (hf : ∀ q ∈ Q, (I.filter (p · = q)).card = c) (w : b → ℝ) : ∑ x ∈ I, w
 (p x) = c * ∑ q ∈ Q, w q := by
 rw [← Finset.sum_fiberwise_of_maps_to hm,Finset.mul_sum];exact Finset.sum_congr rfl fun q h =>
  by rw [Finset.sum_congr rfl fun _ m => congrArg w (Finset.mem_filter.mp m).2,Finset.sum_const,
   hf q h,nsmul_eq_mul]
private lemma c3_rm {G} [Group G] {H : Subgroup G} {F : Finset G}
 (hF : ∀ g, g ∈ F ↔ g ∈ H) {s : G} (hs : s ∈ H) (w : G → ℝ) : ∑ g ∈ F, w (g * s) = ∑ g ∈ F, w g :=
 Finset.sum_equiv (Equiv.mulRight s) (fun _ => by simp [hF, mul_mem_cancel_right hs]) (by simp)
private lemma c3_qt {G a} [Group G] {K1 K2 : Subgroup G} (h12 : K1 ≤
 K2) {F1 F2 : Finset G} (h1 : ∀ k, k ∈ F1 ↔ k ∈ K1) (h2 : ∀ k, k ∈ F2 ↔ k ∈ K2) (Q : Finset a) (P :
 G → a) (hm : ∀ k ∈ K2, P k ∈ Q) (hs : ∀ q ∈ Q, ∃ k ∈ K2, P k = q) (hk : ∀ x ∈ K2, ∀ y ∈ K2, P x = P
 y ↔ x⁻¹ * y ∈ K1) : F2.card = F1.card * Q.card ∧ (∀ w : a → ℝ, ∑ k ∈ F2, w (P k) = F1.card * ∑ q ∈
 Q, w q) ∧ ∀ {f : G → ℝ}, (∀ g, ∀ u ∈ K1, f (g * u) = f g) → ∀ g, ∃ w : a → ℝ, ∀ k ∈ K2, f (g * k) =
 w (P k) := by
 classical
 have hf:=c3_fb F2 Q P (fun k h => hm k ((h2 k).mp h)) F1.card fun q hq => by
  rcases hs q hq with ⟨x,hx,rfl⟩
  rw [show F2.filter (P · = P x)=F1.image (x * ·) from Finset.ext fun k => by
   simp only [Finset.mem_filter,Finset.mem_image,h1,h2]
   exact ⟨fun ⟨m,e⟩ => ⟨x⁻¹ * k,(hk x hx k m).mp e.symm,mul_inv_cancel_left ..⟩,
    by rintro ⟨u,m,rfl⟩;exact ⟨mul_mem hx (h12 m),(hk _ (mul_mem hx (h12 m)) x hx).mpr
     (by simpa [mul_assoc] using inv_mem m)⟩⟩,
   Finset.card_image_of_injective _ (mul_right_injective x)]
 refine ⟨by exact_mod_cast (by simpa using hf fun _ => 1 : (F2.card : ℝ)=F1.card*Q.card),hf,
  fun {f} hi g => ⟨fun q =>
  f (g*if h : q ∈ Q then (hs q h).choose else 1),
  fun k m => ?_⟩⟩
 have hq:=hm k m;dsimp only;rw [dif_pos hq];rcases (hs (P k) hq).choose_spec with ⟨r,e⟩
 simpa only [mul_assoc,mul_inv_cancel_left] using hi (g*(hs _ hq).choose) _ ((hk _ r k m).mp e)
private lemma chain_extend {n : ℕ} {α : Type} {K₁ K₂ : Subgroup (Equiv.Perm (Sticker n))} {c₁ : ℕ}
 {L₁ invG : ℝ} (h1 : ChainProp n K₁ c₁ L₁) (h12 : K₁ ≤ K₂) (h2G : K₂ ≤ RubikGroup n) (h2N : ∀ g ∈
 RubikGroup n, ∀ k ∈ K₂, g⁻¹ * k * g ∈ K₂) (Q : Finset α) (hQ : 2 ≤ Q.card) (Φ : Equiv.Perm (Sticker
 n) → α) (hmem : ∀ k ∈ K₂, Φ k ∈ Q) (hsurj : ∀ q ∈ Q, ∃ k ∈ K₂, Φ k = q) (hker : ∀ a ∈ K₂, ∀ b ∈ K₂,
 Φ a = Φ b ↔ a⁻¹ * b ∈ K₁) (hinvG0 : 0 ≤ invG) (hinvG : invG ≤ 276) (hstep : ∀ (Gf K₂f : Finset
 (Equiv.Perm (Sticker n))), (∀ g, g ∈ Gf ↔ g ∈ RubikGroup n) → (∀ k, k ∈ K₂f ↔ k ∈ K₂) → ∀ f :
 Equiv.Perm (Sticker n) → ℝ, (∀ g, ∀ u ∈ K₁, f (g * u) = f g) → (∀ g ∈ RubikGroup n, ∑ k ∈ K₂f, f (g
 * k) = 0) → ∑ g ∈ Gf, f g ^ 2 ≤ invG * qtmUnnormDir n Gf f) : ChainProp n K₂ (c₁ * Q.card) (L₁ +
 (12 + 4 * Real.log (Q.card : ℝ)) * invG) := by
 classical
 rcases h1 with ⟨h1G,h1N,hc1,hc1p,hL1,hIH⟩;set G:=RubikGroup n
 let P (H : Subgroup (Equiv.Perm (Sticker n))):=Set.toFinite (α := Equiv.Perm (Sticker n)) H
 let t1:=P K₁; let t2:=P K₂; let tG:=P G
 let i1:=t1.fintype;let i2:=t2.fintype;let iG:=tG.fintype;let F1:=t1.toFinset
 have C k : k ∈ F1 ↔ k ∈ K₁ := t1.mem_toFinset
 have B : Nat.card K₁ = F1.card := @natCard_subgroup_eq _ _ K₁ i1
 have hlg : 0 ≤ 12+4*Real.log Q.card:=by
  linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q.card) : (1 : ℝ) ≤ Q.card)]
 refine ⟨h2G,h2N,(@natCard_subgroup_eq _ _ K₂ i2).trans ((c3_qt h12 C
  (fun _ => t2.mem_toFinset) Q Φ hmem hsurj hker).1.trans (by rw [← B,hc1])),
  Nat.mul_pos hc1p (by omega),
  add_nonneg hL1 (mul_nonneg hlg hinvG0),fun Gf hGf F2 hF2 f => ?_⟩
 rcases c3_qt h12 C hF2 Q Φ hmem hsurj hker with ⟨hc2,hfb,hrep⟩
 have L : @Set.toFinset _ G iG=Gf:=Finset.ext fun g => tG.mem_toFinset.trans (hGf g).symm
 have N : @Set.toFinset _ K₂ i2=F2:=Finset.ext fun k => t2.mem_toFinset.trans (hF2 k).symm
 have c2e : Nat.card K₂ = F2.card:=N ▸ @natCard_subgroup_eq _ _ K₂ i2
 have K : (0 : ℝ) < F1.card:=Nat.cast_pos.mpr (B ▸ hc1 ▸ hc1p)
 have M : (0 : ℝ) < F2.card:=hc2 ▸ Nat.cast_pos.mpr (Nat.mul_pos (B ▸ hc1 ▸ hc1p) (by omega))
 have avS {H : Subgroup (Equiv.Perm (Sticker n))} {F} (hF : ∀ x,x ∈ F ↔ x ∈ H) {S : Finset _}
  (hp : (0 : ℝ) < S.card)
  (hS : ∀ u ∈ S,u ∈ H) (w : _ → ℝ) :
   ∑ x ∈ F,w x=(S.card : ℝ)⁻¹ * ∑ x ∈ F, ∑ u ∈ S,w (x*u):=by
  rw [Finset.sum_comm,Finset.sum_congr rfl fun u m => c3_rm hF (hS u m) w,
   Finset.sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ hp.ne']
 have J (w : _ → ℝ) g : ∑ k ∈ F2,w (g*k) =
  (F1.card : ℝ)⁻¹ * ∑ k ∈ F2, ∑ u ∈ F1,w (g*k*u):=by
  simpa only [mul_assoc] using avS hF2 K (fun u m => h12 ((C u).mp m)) (w <| g * ·)
 let av := @subgAvg _ _ K₁ i1 f;let r2i:=(F2.card : ℝ)⁻¹; let qD:=qtmUnnormDir n Gf
 refine ⟨fun hz2 => ?_, ?_⟩
 · have sp := @subgAvg_orth_split _ _ G K₁ iG i1 h1G f;rw [L] at sp
   have:=(hIH Gf hGf F1 C fun x => f x - av x).1 fun g _ =>
    (mul_eq_zero.mp (sp.2.2 g)).resolve_left (inv_ne_zero (B.symm ▸ K.ne'))
   have:=(hstep Gf F2 hGf hF2 av (fun g _ => @subgAvg_right_inv _ _ K₁ i1 f g _) fun g hg => by
    change ∑ k ∈ F2,(Nat.card K₁ : ℝ)⁻¹ * ∑ u ∈ F1,f (g*k*u)=0
    rw [B, ← Finset.mul_sum, ← J f g,hz2 g hg]).trans
    (mul_le_mul_of_nonneg_right hinvG (qtmUnnormDir_nonneg n Gf av))
   have : qD f =
    qD (fun x => f x - av x)+qD av:=by
    dsimp only [qD];unfold qtmUnnormDir;simp_rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_)
    unfold edgeSqSum;rw [← L]
    exact @subgAvg_dirichlet_split _ _ G K₁ iG i1 h1G h1N _ (qtmMove_mem_rubik n r m) f
   linarith [sp.1]
 · let rm := @subgRms _ _ K₁ i1 f;let mu := @subgAvg _ _ K₂ i2 rm
   have r1 := @subgRms_right_inv _ _ K₁ i1 f;have m2 := @subgAvg_right_inv _ _ K₂ i2 rm
   have D x : rm x ^ 2=(F1.card : ℝ)⁻¹ * ∑ u ∈ F1,f (x*u) ^ 2 :=
    (@subgRms_sq _ _ K₁ i1 f x).trans (by rw [B];rfl)
   have nz {S : Finset _} {y} (x) (hp : (0 : ℝ) < S.card) (hy : y ∈ S) (E : f (x*y) ^ 2 ≠ 0) :
    (S.card : ℝ)⁻¹ * ∑ z ∈ S,f (x*z) ^ 2 ≠ 0:=fun e => E <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp ((mul_eq_zero.mp e).resolve_left
    (inv_ne_zero hp.ne')) _ hy
   have hch g (_ : g ∈ Gf) : cosetEnt F2 f g =
    r2i*(∑ k ∈ F2,cosetEnt F1 f (g*k))+cosetEnt F2 rm g:=by
    unfold cosetEnt;dsimp only [r2i];simp only [← D]
    set m:=(F2.card : ℝ)⁻¹ * ∑ k ∈ F2,f (g*k) ^ 2
    rw [show (F2.card : ℝ)⁻¹ * ∑ k ∈ F2,rm (g*k) ^ 2=m by
     simp_rw [D, ← Finset.mul_sum, ← J (f · ^ 2) g];rfl,
     J (fun x => f x ^ 2*Real.log (f x ^ 2 / m)) g,Finset.mul_sum, ← mul_add,
     ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    rw [Finset.sum_congr rfl fun u hu => by
     set a:=f (g*k*u) ^ 2;set r:=rm (g*k) ^ 2
     change a*Real.log (a / m)=a*Real.log (a / r)+a*Real.log (r / m)
     by_cases E : a=0; · simp [E]
     have hr : r ≠ 0:=by rw [show r=_ from D _];exact nz (g*k) K hu E
     rw [← div_mul_div_cancel₀ hr,Real.log_mul (div_ne_zero E hr) (div_ne_zero hr (nz g M
      ((hF2 _).mpr (mul_mem ((hF2 k).mp hk) (h12 ((C u).mp hu)))) (by rwa [← mul_assoc]))),
      mul_add],
     Finset.sum_add_distrib,mul_add, ← Finset.sum_mul, ← mul_assoc, ← D]
   have hsh (w : _ → ℝ) : ∑ g ∈ Gf,r2i * ∑ k ∈ F2,w (g*k) = ∑ g ∈ Gf,w g:=by
    rw [← Finset.mul_sum, ← avS hGf M (fun k m => h2G ((hF2 k).mp m)) w]
   have hqe g (_ : g ∈ Gf) : cosetEnt F2 rm g ≤ (12+4*Real.log Q.card) *
    (r2i * ∑ k ∈ F2,(rm (g*k) - mu (g*k)) ^ 2):=by
    rcases hrep (fun x _ => r1 x) g with ⟨w,hw⟩
    have hr (u : _ → ℝ) (v : α → ℝ) (h : ∀ k ∈ K₂, u k=v (Φ k)) :
     r2i * ∑ k ∈ F2,u k=(Q.card : ℝ)⁻¹ * ∑ q ∈ Q,v q:=by
     dsimp only [r2i]
     rw [Finset.sum_congr rfl fun k m => h k ((hF2 k).mp m),hfb,hc2,Nat.cast_mul,
      mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ K.ne']
    have E k (m : k ∈ K₂) : rm (g*k) = |w (Φ k)| :=
     hw k m ▸ (abs_of_nonneg (Real.sqrt_nonneg _)).symm
    have hq:=hr (fun k => rm (g*k) ^ 2) (w · ^ 2) fun k m => congrArg (· ^ 2) (hw k m)
    have hm : mu g=(Q.card : ℝ)⁻¹ * ∑ q ∈ Q, |w q| := by
     change (Nat.card K₂ : ℝ)⁻¹ * _=_;rw [c2e,N];exact hr _ _ E
    unfold cosetEnt;rw [hq,hr _ (fun q => w q ^ 2*Real.log (w q ^ 2 / _)) fun k m =>
     congrArg (fun x => x ^ 2*Real.log (x ^ 2 / _)) (hw k m),hr _ (fun q => (|w q| - _) ^ 2)
     fun k m => congrArg₂ (fun x y => (x - y) ^ 2) (E k m) ((m2 g m).trans hm)]
    exact finite_entropy_le_log_mul_var Q hQ w
   have st:=hstep Gf F2 hGf hF2 (fun x => rm x - mu x)
    (fun g _ u => congrArg₂ (· - ·) (r1 g u) (m2 g (h12 u))) fun g _ => by
     have:=(@subgAvg_orth_split _ _ G K₂ iG i2 h2G rm).2.2 g
     change (Nat.card K₂ : ℝ)⁻¹ * _=0 at this;rw [c2e,N] at this
     exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero M.ne')
   have hd : qD (fun x => rm x - mu x) ≤ qD f :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun m _ => by
     have h:=qtmMove_mem_rubik n r m;unfold edgeSqSum;rw [← L]
     linarith [@subgAvg_dirichlet_split _ _ G K₂ iG i2 h2G h2N _ h rm, @subgRms_dirichlet_le _ _
      G K₁ iG i1 h1G h1N _ h f,Finset.sum_nonneg fun g (_ : g ∈ @Set.toFinset _ G iG) =>
      sq_nonneg (mu g - mu (g*qtmMove n r m))])
     (by positivity)
   rw [Finset.sum_congr rfl hch,Finset.sum_add_distrib,hsh]
   linarith [(hIH Gf hGf F1 C f).2,(Finset.sum_le_sum hqe).trans_eq
    (by rw [← Finset.mul_sum,hsh fun x => (rm x - mu x) ^ 2]),
    mul_le_mul_of_nonneg_left (st.trans (mul_le_mul_of_nonneg_left hd hinvG0)) hlg]
private lemma c3_al {k} (S : Subgroup (alternatingGroup (Fin k))) (hc : ∀ a b d (h1 : a ≠ b)
 (h2 : b ≠ d) (h3 : a ≠ d), ⟨Equiv.swap a b * Equiv.swap b d, threeCycle_mem_alt ⟨a, b, d, h1, h2,
 h3, rfl⟩⟩ ∈ S) (s) : s ∈ S := by
 let C:=S.map (alternatingGroup (Fin k)).subtype
 have h1 {a b d} (u : a ≠ b) (v : b ≠ d) : Equiv.swap a b*Equiv.swap b d ∈ C :=
  if h : a=d then by rw [h,Equiv.swap_comm d b,Equiv.swap_mul_self];exact one_mem C
  else ⟨_,hc a b d u v h,rfl⟩
 have hp {a b c d} (u : a ≠ b) (v : c ≠ d) : Equiv.swap a b*Equiv.swap c d ∈ C :=
  if h : b=c then by subst h;exact h1 u v else by
   simpa only [mul_assoc, ← mul_assoc (Equiv.swap b c),Equiv.swap_mul_self,one_mul] using
    mul_mem (h1 u h) (h1 h v)
 have h:=Equiv.Perm.swap_induction_on (motive:=fun g => if Equiv.Perm.sign g=1 then g ∈ C
  else ∀ a b,a ≠ b → Equiv.swap a b*g ∈ C) s.1 (by simp [one_mem C]) fun g x y xy ih => by
   rw [map_mul,Equiv.Perm.sign_swap xy,neg_one_mul]
   rcases Int.units_eq_one_or (Equiv.Perm.sign g) with e | e <;> rw [e] at ih ⊢
   · simp only [if_true] at ih;rw [if_neg (by rintro ⟨⟩)]
     exact fun a b u => mul_assoc _ _ g ▸ mul_mem (hp u xy) ih
   · rw [neg_neg,if_pos rfl];rw [if_neg (by rintro ⟨⟩)] at ih;exact ih x y xy
 rw [if_pos (Equiv.Perm.mem_alternatingGroup.mp s.2)] at h;rcases h with ⟨_,m,e⟩
 exact Subtype.ext e ▸ m
private lemma quot_coset_gap_lift {n : ℕ} {α : Type} {K₁ K₂ : Subgroup (Equiv.Perm (Sticker n))}
 (h12 : K₁ ≤ K₂) (h2G : K₂ ≤ RubikGroup n) {Gf K₂f : Finset (Equiv.Perm (Sticker n))} (hGf : ∀ g, g
 ∈ Gf ↔ g ∈ RubikGroup n) (hK₂f : ∀ k, k ∈ K₂f ↔ k ∈ K₂) (Q : Finset α) (hQp : 0 < Q.card) (Φ :
 Equiv.Perm (Sticker n) → α) (hmem : ∀ k ∈ K₂, Φ k ∈ Q) (hsurj : ∀ q ∈ Q, ∃ k ∈ K₂, Φ k = q) (hker :
 ∀ a ∈ K₂, ∀ b ∈ K₂, Φ a = Φ b ↔ a⁻¹ * b ∈ K₁) {ι : Type} (I : Finset ι) (z : ι → Equiv.Perm
 (Sticker n)) (hz : ∀ i ∈ I, z i ∈ K₂) (act : ι → α → α) (hact : ∀ i ∈ I, ∀ k ∈ K₂, Φ (k * z i) =
 act i (Φ k)) {C : ℝ} (hqgap : ∀ ψ : α → ℝ, (∑ q ∈ Q, ψ q = 0) → C * (∑ q ∈ Q, ψ q ^ 2) ≤ ∑ i ∈ I, ∑
 q ∈ Q, (ψ q - ψ (act i q)) ^ 2) (f : Equiv.Perm (Sticker n) → ℝ) (hinv : ∀ g, ∀ u ∈ K₁, f (g * u) =
 f g) (hz2 : ∀ g ∈ RubikGroup n, ∑ k ∈ K₂f, f (g * k) = 0) : C * (∑ g ∈ Gf, f g ^ 2) ≤ ∑ i ∈ I,
 edgeSqSum n Gf f (z i) := by
 classical
 have t1:=Set.toFinite (α := Equiv.Perm (Sticker n)) K₁
 rcases c3_qt h12 (fun _ => t1.mem_toFinset) hK₂f Q Φ hmem hsurj hker with ⟨hc2,hfb,hrep⟩
 have D : (0 : ℝ) < t1.toFinset.card :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,t1.mem_toFinset.mpr (one_mem _)⟩)
 have hs:=Finset.sum_le_sum (s:=Gf) fun g hg => show C * ∑ k ∈ K₂f,f (g*k) ^ 2 ≤
  ∑ i ∈ I, ∑ k ∈ K₂f,(f (g*k) - f (g*k*z i)) ^ 2 by
  rcases hrep hinv g with ⟨w,hw⟩
  have B (u : _ → ℝ) (v : α → ℝ) (h : ∀ k ∈ K₂, u k=v (Φ k)) : ∑ k ∈ K₂f,u k =
   t1.toFinset.card * ∑ q ∈ Q,v q:=(Finset.sum_congr rfl fun k m => h k ((hK₂f k).mp m)).trans
   (hfb v)
  have h0:=(B _ w hw).symm.trans (hz2 g ((hGf g).mp hg))
  rw [B _ (w · ^ 2) fun k m => by simp [hw k m],Finset.sum_congr rfl fun i hi =>
   B _ (fun q => (w q - w (act i q)) ^ 2) fun k m => by
    simp [hw k m,mul_assoc,hw _ (mul_mem m (hz i hi)),hact i hi k m],
   ← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hqgap w ((mul_eq_zero.mp h0).resolve_left D.ne')) D.le
 have hsh (w : _ → ℝ) : ∑ g ∈ Gf, ∑ k ∈ K₂f,w (g*k)=K₂f.card * ∑ g ∈ Gf,w g:=by
  rw [Finset.sum_comm,Finset.sum_congr rfl fun k h => c3_rm hGf (h2G ((hK₂f k).mp h)) w,
   Finset.sum_const,nsmul_eq_mul]
 rw [← Finset.mul_sum,hsh (f · ^ 2),mul_left_comm,Finset.sum_comm,
  Finset.sum_congr rfl fun i _ => hsh fun x => (f x - f (x*z i)) ^ 2, ← Finset.mul_sum] at hs
 exact le_of_mul_le_mul_left hs (by rw [hc2,Nat.cast_mul];exact mul_pos D (by positivity))
private lemma alt_step_extend {n k : ℕ} (hk : 3 ≤ k) (hk24 : k ∣ 24) {K₁ K₂ : Subgroup (Equiv.Perm
 (Sticker n))} {c₁ : ℕ} {L₁ : ℝ} (h1 : ChainProp n K₁ c₁ L₁) (h12 : K₁ ≤ K₂) (h2G : K₂ ≤ RubikGroup
 n) (h2N : ∀ g ∈ RubikGroup n, ∀ k ∈ K₂, g⁻¹ * k * g ∈ K₂) (φ : RubikGroup n →* Equiv.Perm (Fin k))
 (hmemA : ∀ x (hx : x ∈ K₂), φ ⟨x, h2G hx⟩ ∈ alternatingGroup (Fin k)) (hker1 : ∀ x (hx : x ∈ K₂), φ
 ⟨x, h2G hx⟩ = 1 ↔ x ∈ K₁) (a₀ : Fin k) (L M : ℕ) (hLM : ((k - 1 : ℕ) : ℝ) * (L : ℝ) * (M : ℝ) / 36
 ≤ 276) (πrot : Fin 24 → Equiv.Perm (Fin k)) (hstab : ∀ a : Fin k, (Finset.univ.filter fun ρ : Fin
 24 => πrot ρ a₀ = a).card = 24 / k) (z : Fin k → Fin k → Fin 24 → Equiv.Perm (Sticker n)) (hzK : ∀
 j₁ j₂ ρ, j₁ ≠ a₀ → j₂ ≠ a₀ → j₂ ≠ j₁ → z j₁ j₂ ρ ∈ K₂) (hzφ : ∀ j₁ j₂ ρ (hj₁ : j₁ ≠ a₀) (hj₂ : j₂ ≠
 a₀) (h12' : j₂ ≠ j₁), φ ⟨z j₁ j₂ ρ, h2G (hzK j₁ j₂ ρ hj₁ hj₂ h12')⟩ = Equiv.swap (πrot ρ a₀) (πrot
 ρ j₁) * Equiv.swap (πrot ρ j₁) (πrot ρ j₂)) (hzdir : ∀ (Gf : Finset (Equiv.Perm (Sticker n))), (∀
 g, g ∈ Gf ↔ g ∈ RubikGroup n) → ∀ f : Equiv.Perm (Sticker n) → ℝ, ∀ j₁ j₂, j₁ ≠ a₀ → j₂ ≠ a₀ → j₂ ≠
 j₁ → ∑ ρ : Fin 24, edgeSqSum n Gf f (z j₁ j₂ ρ) ≤ 4 * (L : ℝ) * (M : ℝ) * qtmUnnormDir n Gf f) :
 ChainProp n K₂ (c₁ * (Nat.factorial k / 2)) (L₁ + (12 + 4 * Real.log ((Nat.factorial k / 2 : ℕ) :
 ℝ)) * (((k - 1 : ℕ) : ℝ) * (L : ℝ) * (M : ℝ) / 36)) := by
 let pr := πrot;let sp:=Equiv.swap (α := Fin k);let tC:=threeCycleSet k
 let Q : Finset (alternatingGroup (Fin k)):=Finset.univ
 have hQc : Q.card=Nat.factorial k / 2:=Finset.card_univ.trans (card_alt_fin (by omega))
 have hQ2 : 2 ≤ Q.card:=by rw [hQc];have : 6 ≤ _:=Nat.factorial_le hk;omega
 let S : Finset (Fin k × Fin k):=Finset.univ.filter fun p => p.1 ≠ a₀ ∧ p.2 ≠ a₀ ∧ p.2 ≠ p.1
 have hSc : S.card=(k - 1)*(k - 2):=by
  rw [show S=(Finset.univ.erase a₀).offDiag from Finset.ext fun ⟨_,y⟩ => by
   simp [S,ne_comm (a:=y)],Finset.offDiag_card,Finset.card_erase_of_mem
   (by simp),Finset.card_fin, ← Nat.mul_sub_one];rfl
 let I:=S ×ˢ (Finset.univ : Finset (Fin 24))
 have B {t} (h : t ∈ I):=(Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
 let G (t : (Fin k × Fin k) × Fin 24) :=
  sp (pr t.2 a₀) (pr t.2 t.1.1)*sp (pr t.2 t.1.1) (pr t.2 t.1.2)
 have hcm {t} (h : t ∈ I) : G t ∈ tC:=⟨_,_,_,(pr t.2).injective.ne
  (B h).1.symm,(pr t.2).injective.ne (B h).2.2.symm,(pr t.2).injective.ne (B h).2.1.symm,
  rfl⟩
 have hCf c (hc : c ∈ tC) : (I.filter (G · = c)).card=3*(24 / k):=by
  rcases hc with ⟨a,b,d,ab,bd,ad,rfl⟩
  let F u v w : Finset ((Fin k × Fin k) × Fin 24):=(Finset.univ.filter (pr · a₀ = u)).image
   fun r => (((pr r)⁻¹ v,(pr r)⁻¹ w),r)
  have U u v w : (F u v w).card=24 / k :=
   (Finset.card_image_of_injective _ fun _ _ => congrArg Prod.snd).trans (hstab u)
  have W {u v w} t : t ∈ F u v w ↔
   (pr t.2 a₀, pr t.2 t.1.1,pr t.2 t.1.2)=(u,v,w):=by
   rcases t with ⟨⟨x,y⟩,r⟩;simp only [F,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
    true_and,Prod.mk.injEq,Equiv.Perm.inv_eq_iff_eq]
   exact ⟨by rintro ⟨_,u,⟨rfl,rfl⟩,rfl⟩;simp [u],
    fun ⟨u,v,w⟩ => ⟨r,u,⟨v.symm,w.symm⟩,rfl⟩⟩
  have V {u1 v1 w1 u2 v2 w2} (h : u1 ≠ u2) : Disjoint (F u1 v1 w1) (F u2 v2 w2) :=
   Finset.disjoint_left.mpr fun t m1 m2 => h ((Prod.mk.inj ((W t).mp m1)).1.symm.trans
   (Prod.mk.inj ((W t).mp m2)).1)
  have D {x y z : Fin k} (u : x ≠ y) (v : x ≠ z):=Equiv.swap_apply_of_ne_of_ne u v
  set w0:=sp a b*sp b d
  have T {x y w : Fin k} (u : x ≠ y) (v : y ≠ w) (z : x ≠ w) :
   sp y w*sp w x=sp x y*sp y w:=Equiv.ext fun i => by
   rcases eq_or_ne i x with rfl | p; · simp [sp,D u z]
   rcases eq_or_ne i y with rfl | q; · simp [sp,D v u.symm,D z.symm v.symm]
   rcases eq_or_ne i w with rfl | r; · simp [sp,D u z]
   simp [sp,D r p,D q r,D p q]
  have eF : I.filter (G · = w0)=F a b d ∪ (F b d a ∪ F d a b):=Finset.ext fun t => by
   simp only [Finset.mem_filter,Finset.mem_union,W,Prod.mk.injEq]
   refine ⟨fun ⟨ht,e⟩ => ?_,fun h => ?_⟩
   · have K {x y}:=(pr t.2).injective.ne (a₁ := x) (a₂ := y);have u1:=K (B ht).1.symm
     have E : w0 (pr t.2 a₀)=pr t.2 t.1.1:=e ▸ by simp [G,sp,D u1 (K (B ht).2.1.symm)]
     have H : w0 (pr t.2 t.1.1)=pr t.2 t.1.2:=e ▸ by
      simp [G,sp,D (K (B ht).2.1) (K (B ht).2.2)]
     have sa : w0 a=b:=by simp [w0,sp,D ab ad]
     have sb : w0 b=d:=by simp [w0,sp,D ad.symm bd.symm]
     have sd : w0 d=a:=by simp [w0,sp]
     by_cases c1 : pr t.2 a₀ = a
     · rw [c1,sa] at E;rw [← E,sb] at H;exact Or.inl ⟨c1,E.symm,H.symm⟩
     by_cases c2 : pr t.2 a₀ = b
     · rw [c2,sb] at E;rw [← E,sd] at H;exact Or.inr (Or.inl ⟨c2,E.symm,H.symm⟩)
     by_cases c3 : pr t.2 a₀ = d
     · rw [c3,sd] at E;rw [← E,sa] at H;exact Or.inr (Or.inr ⟨c3,E.symm,H.symm⟩)
     exact (u1 (by simp [← E,w0,sp,D c2 c3,D c1 c2])).elim
   · have mk {u v w} (h1 : u ≠ v) (h2 : v ≠ w) (h3 : u ≠ w)
      (e : pr t.2 a₀ = u ∧ pr t.2 t.1.1=v ∧ pr t.2 t.1.2=w)
      (ec : sp u v*sp v w=w0) : t ∈ I ∧ G t=w0:=⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun g => h1 (e.1.symm.trans (g ▸ e.2.1)),
      fun g => h3 (e.1.symm.trans (g ▸ e.2.2)),fun g => h2 (e.2.1.symm.trans (g ▸ e.2.2))⟩,
      by simp⟩,by dsimp only [G];rw [e.1,e.2.1,e.2.2];exact ec⟩
     exact h.elim (fun x => mk ab bd ad x rfl) fun h => h.elim
      (fun x => mk bd ad.symm ab.symm x (T ab bd ad)) fun x => mk ad.symm ab bd.symm x
      ((T bd ad.symm ab.symm).trans (T ab bd ad))
  rw [eF,Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨V ab,V ad⟩),
   Finset.card_union_of_disjoint (V bd),U,U,U];omega
 classical
 let N : K₂ →* alternatingGroup (Fin k) :=
  { toFun:=fun x => ⟨φ ⟨x.1,h2G x.2⟩,hmemA x.1 x.2⟩,map_one' := Subtype.ext (map_one φ),
    map_mul' := fun a b => Subtype.ext (φ.map_mul ⟨_,h2G a.2⟩ ⟨_,h2G b.2⟩) }
 let P (x : Equiv.Perm (Sticker n)):=if hx : x ∈ K₂ then N ⟨x,hx⟩ else 1
 have hs q (_ : q ∈ Q) : ∃ x ∈ K₂, P x=q:=by
  rcases c3_al N.range (fun a b d ab bd ad => by
   rcases Finset.card_pos.mp (hstab a ▸ Nat.div_pos (Nat.le_of_dvd (by omega) hk24)
    (by omega)) with ⟨r,hr⟩
   have ha:=(Finset.mem_filter.mp hr).2
   have ne {x} (h : a ≠ x) : (pr r)⁻¹ x ≠ a₀ := fun e => h (by rw [← ha, ← e];simp [pr])
   have n3 : (pr r)⁻¹ d ≠ (pr r)⁻¹ b:=(pr r).symm.injective.ne bd.symm
   exact ⟨⟨_,hzK _ _ r (ne ab) (ne ad) n3⟩,Subtype.ext
    (by change φ _=_;rw [hzφ _ _ r (ne ab) (ne ad) n3,ha];simp [pr])⟩) q with ⟨⟨x,hx⟩,rfl⟩
  exact ⟨x,hx,dif_pos hx⟩
 have hkr a (ha : a ∈ K₂) b (hb : b ∈ K₂) : P a=P b ↔ a⁻¹ * b ∈ K₁ := by
  simp only [P,dif_pos ha,dif_pos hb,Subtype.ext_iff,N,MonoidHom.coe_mk,OneHom.coe_mk,
   ← hker1 _ (mul_mem (inv_mem ha) hb)]
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul];rfl
 refine hQc ▸ chain_extend h1 h12 h2G h2N Q hQ2 P (fun _ _ => by simp [Q]) hs hkr
  (by positivity) hLM fun Gf F2 hGf hF2 f hinv hz2 => ?_
 let J (c : Equiv.Perm (Fin k)) (q : alternatingGroup (Fin k)) : alternatingGroup (Fin k) :=
  if hc : c ∈ tC then ⟨q.1*c,mul_mem q.2 (threeCycle_mem_alt hc)⟩ else q
 have h3c : 3*Nat.card tC=k*(k - 1)*(k - 2):=by
  rw [card_threeCycleSet];rcases (by omega : 3 ∣ k ∨ 3 ∣ k - 1 ∨ 3 ∣ k - 2) with h | h | h <;>
   refine Nat.mul_div_cancel' ?_
  exacts [(h.mul_right _).mul_right _,(h.mul_left _).mul_right _,h.mul_left _]
 have zK {t} (h : t ∈ I):=hzK t.1.1 t.1.2 t.2 (B h).1 (B h).2.1 (B h).2.2
 have hlf:=quot_coset_gap_lift h12 h2G hGf hF2 Q (by omega) P (fun _ _ => by simp [Q]) hs
  hkr I (fun t => z t.1.1 t.1.2 t.2) (fun _ => zK) (J <| G ·) (fun t h x m => by
   simp only [P,J,dif_pos (mul_mem m (zK h)),dif_pos m,dif_pos (hcm h),Subtype.ext_iff,
    N,MonoidHom.coe_mk,OneHom.coe_mk]
   exact (φ.map_mul ⟨x,h2G m⟩ ⟨_,_⟩).trans (congrArg _ (hzφ _ _ _ (B h).1 (B h).2.1
    (B h).2.2)))
  (C:=144*(k - 2 : ℕ)) (fun w hw0 => by
   have ag:=alt_threeCycle_dirichlet_ge k hk w hw0
   have : 0 < Nat.card tC:=by
    have:=Nat.mul_pos (Nat.mul_pos (by omega : 0 < k) (by omega : 0 < k - 1))
     (by omega : 0 < k - 2);omega
   rw [show (∑ᶠ c : tC,_)=_ from (finsum_congr fun c => Finset.sum_congr rfl
    fun q _ => by dsimp only [J];rw [dif_pos c.2]).trans (finsum_subtype_eq_sum _
    fun c => ∑ q ∈ Q,(w q - w (J c q)) ^ 2),le_inv_mul_iff₀ (by positivity)] at ag
   rw [c3_fb I tC.toFinset G (fun _ h => Set.mem_toFinset.mpr (hcm h)) _
    (fun c m => hCf c (Set.mem_toFinset.mp m)) fun c => ∑ q ∈ Q,(w q - w (J c q)) ^ 2]
   have h3R : (3 : ℝ)*Nat.card tC=k*(k - 1)*(k - 2 : ℕ):=by
    simpa [Nat.cast_sub (by omega : 1 ≤ k)] using congrArg (Nat.cast (R := ℝ)) h3c
   have hkR : (k : ℝ)*(24 / k : ℕ)=24:=by exact_mod_cast Nat.mul_div_cancel' hk24
   have hk1 : (k : ℝ) - 1 ≠ 0:=by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
   have cf : (3*(24 / k) : ℕ)*(2*(Nat.card tC : ℝ)*(3 / (k - 1))) =
    144*(k - 2 : ℕ):=by
    push_cast;set d:=((24 / k : ℕ) : ℝ);set t:=(Nat.card tC : ℝ)
    rw [show 3*d*(2*t*(3 / (k - 1)))=6*d*(3*t) / (k - 1) by ring1,
     div_eq_iff hk1,h3R,show 6*d*(k*(k - 1)*(k - 2 : ℕ)) =
      6*(k*d)*(k - 2 : ℕ)*(k - 1) by ring1,hkR];ring1
   rw [← cf,mul_assoc];exact mul_le_mul_of_nonneg_left (by rwa [mul_assoc]) (by positivity))
  f hinv hz2
 have hub : ∑ t ∈ I,edgeSqSum n Gf f (z t.1.1 t.1.2 t.2) ≤
  ((k - 1 : ℕ) : ℝ)*(k - 2 : ℕ)*(4*L*M*qtmUnnormDir n Gf f):=by
  rw [Finset.sum_product];refine (Finset.sum_le_sum fun p hp => ?_).trans
   (by rw [Finset.sum_const,hSc,nsmul_eq_mul,Nat.cast_mul])
  rcases (Finset.mem_filter.mp hp).2 with ⟨a,b,c⟩;exact hzdir Gf hGf f p.1 p.2 a b c
 exact le_of_mul_le_mul_left (a:=((k - 2 : ℕ) : ℝ)) (by
  rw [show ((k - 1 : ℕ) : ℝ)*(k - 2 : ℕ)*(4*L*M*qtmUnnormDir n Gf f) =
   144*((k - 2 : ℕ)*((k - 1 : ℕ)*L*M / 36*qtmUnnormDir n Gf f)) by ring1] at hub
  linarith) (Nat.cast_pos.mpr (by omega))
private lemma twistSub_gen {q : ℕ} : ∀ (m : ℕ) (w : Fin q → ZMod 3), w ∈ twistSub q →
 (Finset.univ.filter fun i : Fin q => w i ≠ 0).card ≤ m → ∃ l : List (Fin q × Fin q), (∀ p ∈ l, p.1
 ≠ p.2) ∧ l.foldr (fun p acc => twistStep p.1 p.2 acc) 0 = w
  | 0, w, _, h0 => ⟨[], by simp, funext fun i => by
   by_contra h
   exact (not_le_of_gt (Finset.card_pos.mpr ⟨i, by simpa [eq_comm] using h⟩)) h0⟩
  | m + 1, w, hw, hm => if h : ∃ i, w i ≠ 0 then by
   rcases h with ⟨i, hi⟩
   have ⟨j, ji, hj⟩ : ∃ j, j ≠ i ∧ w j ≠ 0 := by
    by_contra g;have r:=(Finset.mem_filter.mp hw).2
    rw [← Finset.add_sum_erase _ _ (by simp),Finset.sum_eq_zero fun j m =>
     Classical.not_not.mp fun u => g ⟨j,(Finset.mem_erase.mp m).1,u⟩,add_zero] at r
    exact hi r
   have ⟨a,b,ab,wa,wb,h0⟩ : ∃ a b,a ≠ b ∧ w a ≠ 0 ∧ w b ≠ 0 ∧ twistStep a b w i = 0:=by
    rcases zmod3_cases (w i) with e | e | e
    exacts [(hi e).elim,⟨j,i,ji,hj,hi,by simp [twistStep,ji.symm,e]⟩,
     ⟨i,j,ji.symm,hi,hj,by simp only [twistStep,ite_true,e];rfl⟩]
   have : (Finset.univ.filter (twistStep a b w · ≠ 0)).card <
    (Finset.univ.filter (w · ≠ 0)).card:=Finset.card_lt_card <|
    (Finset.ssubset_iff_of_subset fun u m => Finset.mem_filter.mpr ⟨by simp,by
     by_cases ua : u = a; · exact ua ▸ wa
     by_cases ub : u = b; · exact ub ▸ wb
     simpa [twistStep,ua,ub] using (Finset.mem_filter.mp m).2⟩).mpr
    ⟨i,by simp [hi],by simp [h0]⟩
   rcases twistSub_gen m _ (twistStep_mem ab hw) (by omega) with ⟨l,hl,e⟩
   refine ⟨(b,a) :: l,List.forall_mem_cons.mpr ⟨ab.symm,hl⟩, ?_⟩
   rw [List.foldr_cons,e];ext x;by_cases x = a <;> by_cases x = b <;> simp_all [twistStep]
  else ⟨[],by simp,funext fun i => by by_contra g;exact h ⟨i,Ne.symm g⟩⟩
private def checkStab3 {k : ℕ} (eval : List (Fin 36) → Fin k → Fin k) (w : List (Fin 36)) (s1 s2 :
 Fin k → List (Fin 36)) (a₀ b₀ c₀ : Fin k) (dom L M : ℕ) : Bool := ((List.finRange k).all fun i =>
 eval w i == if i == a₀ then b₀ else if i == b₀ then c₀ else if i == c₀ then a₀ else i) &&
 ((List.finRange k).all fun j => (j == a₀) || ((eval (s1 j) a₀ == a₀) && (eval (s1 j) b₀ == j))) &&
 ((List.finRange k).all fun j => (j == a₀) || (j == b₀) || ((eval (s2 j) a₀ == a₀) && (eval (s2 j)
 b₀ == b₀) && (eval (s2 j) c₀ == j))) && ((List.finRange k).all fun j₁ => (List.finRange k).all fun
 j₂ => (j₁ == a₀) || (j₂ == a₀) || (j₂ == b₀) || let full := symConjW (s1 j₁ ++ s2 j₂) w
 (full.all fun c => Nat.ble ((codeSh c).1 + 1) dom) && Nat.ble full.length L && ((List.finRange
 3).all fun sh => Nat.ble dom sh.1 || Nat.ble (shCount sh full) M))
private def stabAllCheck : Bool :=
 let corEv (w : List (Fin 36)) (u : Fin 8) : Fin 8 := (corFind (symEval w (corSymPt u 0))).1
 let midEv (w : List (Fin 36)) (u : Fin 12) : Fin 12 := (midFind (symEval w (midSymPt u false))).1
 checkStab3 (symOrbEval 0) wObl oblS1 oblS2 0 14 4 3 22 12 && checkStab3 (symOrbEval 1) wWing
 wingS1 wingS2 0 5 13 2 24 18 && checkStab3 (symOrbEval 2) wX xS1 xS2 0 14 4 2 24 14 && checkStab3
 (symOrbEval 3) wPlus plusS1 plusS2 0 5 20 2 20 10 && checkStab3 corEv wCor3 corS1 corS2 4 5 7 1 20
 20 && checkStab3 midEv wMid3 midS1 midS2 2 5 10 1 26 26 && ((List.finRange 8).all fun a =>
 ((List.finRange 24).countP fun ρ => (corFind (so3Sym ρ (corSymPt 4 0))).1 == a) == 3) &&
 ((List.finRange 8).all fun a => ((List.finRange 24).countP fun ρ => (corFind (so3Sym ρ (corSymPt 5
 0))).1 == a) == 3) && ((List.finRange 12).all fun a => ((List.finRange 24).countP fun ρ =>
 (midFind (so3Sym ρ (midSymPt 2 false))).1 == a) == 2) && ((List.finRange 8).all fun j => (j == 5)
 || let full := symConjW (corT1 j) wCort
 (full.all fun c => Nat.ble (codeSh c).1 0) && Nat.ble full.length 22 && ((List.finRange 8).all fun
 u => let q := corFind (symEval full (corSymPt u 0))
 (q.1 == u) && (q.2.1 == if u == 5 then 1 else if u == j then 2 else 0))) && ((List.finRange
 12).all fun j => (j == 2) || let full := symConjW (midS1 j) wMidf
 (full.all fun c => Nat.ble (codeSh c).1 0) && Nat.ble full.length 22 && ((List.finRange 12).all
 fun u => let q := midFind (symEval full (midSymPt u false))
 (q.1 == u) && (q.2 == ((u == 2) || (u == j))))) && ((List.finRange 4).all fun tp => (List.finRange
 6).all fun fc => ((List.finRange 24).countP fun i => let p := symOrb tp i
 let f : Fin 6 := if p.1 == -4 then 0 else if p.1 == 4 then 1 else if p.2.1 == -4 then 2 else if
 p.2.1 == 4 then 3 else if p.2.2 == -4 then 4 else 5
 f == fc) == 4)
private lemma c3_mk {k : ℕ} {ev : List (Fin 36) → Fin k → Fin k} {w s1 s2 a b c d L M}
 (h1 : ∀ i : Fin k,
   (ev w i == if i == a then b else if i == b then c else if i == c then a else i) = true)
 (h2 : ∀ j : Fin k, ((j == a) || ((ev (s1 j) a == a) && (ev (s1 j) b == j))) = true)
 (h3 : ∀ j : Fin k,
   ((j == a) || (j == b) || ((ev (s2 j) a == a) && (ev (s2 j) b == b) && (ev (s2 j) c == j))) =
     true)
 (h4 : ∀ j₁ : Fin k,
   let fn (j₂ : Fin k) : Bool := (j₁ == a) || (j₂ == a) || (j₂ == b) ||
     let full := symConjW (s1 j₁ ++ s2 j₂) w
     (full.all fun x => Nat.ble ((codeSh x).1 + 1) d) && Nat.ble full.length L &&
       ((List.finRange 3).all fun sh => Nat.ble d sh.1 || Nat.ble (shCount sh full) M)
   ((List.finRange k).take 12).all fn = true ∧ ((List.finRange k).drop 12).all fn = true) :
 checkStab3 ev w s1 s2 a b c d L M = true := by
 unfold checkStab3;simp only [Bool.and_eq_true]
 refine ⟨⟨⟨List.all_eq_true.mpr fun i _ => h1 i,List.all_eq_true.mpr fun j _ => h2 j⟩,
   List.all_eq_true.mpr fun j _ => h3 j⟩,List.all_eq_true.mpr fun j₁ _ => ?_⟩
 rw [← List.take_append_drop 12 (List.finRange k),List.all_append,Bool.and_eq_true]
 exact h4 j₁
private def c3_fe (tp : Fin 4) (w : List (Fin 36)) (i : Fin 24) : Fin 24 :=
 symOrbIdx tp (symEval w (symOrb tp i))
private lemma c3_se (tp : Fin 4) : symOrbEval tp = c3_fe tp := by
 have hs (w : List (Fin 36)) (i : Fin 24) :
     symOrb tp (symOrbEval tp w i)=symEval w (symOrb tp i):=by
   induction w with
   | nil => rfl
   | cons c v iv => exact (c2_Q tp c _).trans (congrArg (symStep c) iv)
 refine funext fun w => funext fun i => ?_
 cases w with
 | nil => fin_cases tp <;> fin_cases i <;> rfl
 | cons c v => exact congrArg (fun p => symOrbIdx tp (symStep c p)) (hs v i)
private lemma c3_ow : checkStab3 (symOrbEval 0) wObl oblS1 oblS2 0 14 4 3 22 12 = true ∧
 checkStab3 (symOrbEval 1) wWing wingS1 wingS2 0 5 13 2 24 18 = true := by
 rw [c3_se 0,c3_se 1]
 exact ⟨c3_mk (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
   (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> exact ⟨rfl,rfl⟩),
  c3_mk (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
   (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> exact ⟨rfl,rfl⟩)⟩
private lemma c3_xp : checkStab3 (symOrbEval 2) wX xS1 xS2 0 14 4 2 24 14 = true ∧ checkStab3
 (symOrbEval 3) wPlus plusS1 plusS2 0 5 20 2 20 10 = true := by
 rw [c3_se 2,c3_se 3]
 exact ⟨c3_mk (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
   (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> exact ⟨rfl,rfl⟩),
  c3_mk (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
   (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> exact ⟨rfl,rfl⟩)⟩
private lemma c3_cm : checkStab3 (fun w u => (corFind (symEval w (corSymPt u 0))).1) wCor3
 corS1 corS2 4 5 7 1 20 20 = true ∧
 checkStab3 (fun w u => (midFind (symEval w (midSymPt u false))).1) wMid3 midS1 midS2 2 5 10 1
  26 26 = true :=
 by constructor <;>
     exact Bool.and_eq_true_iff.mpr ⟨rfl, List.all_eq_true.mpr fun i _ => by fin_cases i <;> rfl⟩
private lemma c3_tw {k α} (a : Fin k) (u : _ → List _) (w) (p : _ → α → _) (f : _ → Fin k × α)
 (t : Fin k → α → α) (o) (ck : _ → _ → _ → Bool)
 (hw : ∀ v b, symEval w (p v b) = p v (t v b)) (he : ∀ j i,
 (let x := symEval (symInvW (u j)) (p i o); x == p (f x).1 (f x).2) = true) (hd : ∀ j, j ≠ a →
 ((symConjW (u j) w).all (fun c => Nat.ble (codeSh c).1 0) &&
 Nat.ble (symConjW (u j) w).length 22) = true) (hb : ∀ j, j ≠ a → ∀ i,
 (let q := f (symEval (symInvW (u j)) (p i o))
  ck j i (f (symEval (u j) (p q.1 (t q.1 q.2))))) = true) : ((List.finRange k).all fun j =>
 (j == a) || let l := symConjW (u j) w
 (l.all fun c => Nat.ble (codeSh c).1 0) && Nat.ble l.length 22 && ((List.finRange k).all fun i =>
 ck j i (f (symEval l (p i o))))) = true :=
 List.all_eq_true.mpr fun j _ => if h : j = a then by simp [h] else Bool.or_eq_true_iff.mpr <|
  Or.inr <| Bool.and_eq_true_iff.mpr ⟨hd j h, List.all_eq_true.mpr fun i _ => by
   simp only [symConjW, List.append_assoc, symEval_append]
   rw [(congrArg (symEval w) (beq_iff_eq.mp (he j i))).trans (hw _ _)]; exact hb j h i⟩
private lemma c3_mf : ((List.finRange 12).all fun j => (j == 2) ||
 let l := symConjW (midS1 j) wMidf
 (l.all fun c => Nat.ble (codeSh c).1 0) && Nat.ble l.length 22 && ((List.finRange 12).all fun u =>
 let q := midFind (symEval l (midSymPt u false))
 (q.1 == u) && (q.2 == ((u == 2) || (u == j))))) = true :=
 c3_tw 2 midS1 wMidf midSymPt midFind (fun v b => xor b ((v == 2) || (v == 5))) false
  (fun j u q => (q.1 == u) && (q.2 == ((u == 2) || (u == j))))
  (fun v b => by fin_cases v <;> cases b <;> rfl) (fun j i => by fin_cases j <;> fin_cases i <;>
   rfl) (fun j _ => by fin_cases j <;> rfl) fun j h i => by
    fin_cases j <;> first | exact absurd rfl h | (fin_cases i <;> rfl)
private lemma stabAllCheck_true : stabAllCheck = true := by
 unfold stabAllCheck;simp only [Bool.and_eq_true]
 exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3_ow.1,c3_ow.2⟩,c3_xp.1⟩,c3_xp.2⟩,c3_cm.1⟩,
  c3_cm.2⟩,rfl⟩,rfl⟩,rfl⟩,c3_tw 5 corT1 wCort corSymPt corFind (fun v o =>
   if v == 5 then o+1 else if v == 7 then o+2 else o) 0
   (fun j u q => (q.1 == u) && (q.2.1 == if u == 5 then 1 else if u == j then 2 else 0))
   (fun v o => by fin_cases v <;> fin_cases o <;> rfl)
   (fun j i => by fin_cases j <;> fin_cases i <;> rfl) (fun j _ => by fin_cases j <;> rfl)
   fun j h i => by fin_cases j <;> first | exact absurd rfl h | (fin_cases i <;> rfl)⟩,
  c3_mf⟩,List.all_eq_true.mpr fun t _ => by fin_cases t <;> rfl⟩
private lemma c3_sb {k k0 dm L M} {ev} (g : List (Fin 36) → Equiv.Perm (Fin k))
 (hg : ∀ l, (∀ x ∈ l, (codeSh x).1 < k0) → ∀ i, ev l i = g l i) (gm : ∀ x y, g (x ++ y) = g x *
 g y) (gi : ∀ x, g (symInvW x) = (g x)⁻¹) {w s1 s2} {a b c j1 j2 : Fin k} (dw : ∀ x ∈ w, (codeSh
 x).1 < k0) (d1 : ∀ j x, x ∈ s1 j → (codeSh x).1 < k0) (d2 : ∀ j x, x ∈ s2 j → (codeSh x).1 < k0)
 (hc : checkStab3 ev w s1 s2 a b c dm L M = true) (h1 : j1 ≠ a) (h2 : j2 ≠ a) (h12 : j2 ≠ j1) :
 let fl := symConjW (s1 j1 ++ s2 (ev (symInvW (s1 j1)) j2)) w; (∀ x ∈ fl, (codeSh x).1 < dm) ∧
 fl.length ≤ L ∧ (∀ s : Fin 3, s.1 < dm → shCount s fl ≤ M) ∧ g fl = Equiv.swap a j1 * Equiv.swap
 j1 j2 := by
 simp only [checkStab3, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_finRange,
  true_implies, beq_iff_eq, Nat.ble_eq] at hc
 rcases hc with ⟨⟨⟨hw, hs1⟩, hs2⟩, hln⟩; rcases (hs1 j1).resolve_left h1 with ⟨e1a, e1b⟩
 rw [hg _ (d1 j1)] at e1a e1b; set j' := ev (symInvW (s1 j1)) j2
 have ej : j' = (g (s1 j1))⁻¹ j2 := by
  rw [← gi, ← hg]; intro _ m; rcases List.mem_map.mp m with ⟨y, hy, rfl⟩
  rw [beq_iff_eq.mp (List.all_eq_true.mp (rfl : ((List.finRange 36).all fun z =>
   codeSh (codeInv z) == codeSh z)=true) y (List.mem_finRange _))]
  exact d1 j1 y (List.mem_reverse.mp hy)
 have e0 : g (s1 j1) j' = j2 := by simp [ej]
 have na : j' ≠ a := fun e => h2 (e0 ▸ e ▸ e1a); have nb : j' ≠ b := fun e => h12 (e0 ▸ e ▸ e1b)
 rcases (hs2 j').resolve_left (by tauto) with ⟨⟨e2a, e2b⟩, e2c⟩; rw [hg _ (d2 j')] at e2a e2b e2c
 rcases (hln j1 j').resolve_left (by tauto) with ⟨⟨hd, hL⟩, hM⟩
 set u := g (s1 j1)*g (s2 j')
 have ua : u a=a := by simp [u, e2a, e1a]
 have ub : u b=j1 := by simp [u, e2b, e1b]
 have uc : u c=j2 := by simp [u, e2c, e0]
 refine ⟨fun x h => Nat.lt_of_succ_le (hd x h), hL, fun s h => (hM s).resolve_left (by omega),
  Equiv.ext fun i => ?_⟩
 simp only [symConjW, gm, gi]; change u (g w (u⁻¹ i))=_; rw [← hg w dw, hw]
 have sw {p q r : Fin k} (a : p ≠ q) (b : p ≠ r) := Equiv.swap_apply_of_ne_of_ne a b
 set x := u⁻¹ i; have xi : u x=i := u.apply_symm_apply i; rw [← xi]; split_ifs with xa xb xc
 · rw [ub, xa, ua]; simp [sw h1.symm h2.symm]
 · rw [uc, xb, ub]; simp [sw h2 h12]
 · rw [ua, xc, uc]; simp
 · have ne {y z} (h : x ≠ y) (e : u y=z) : u x ≠ z := fun q => h (u.injective (q.trans e.symm))
   change u x=Equiv.swap a j1 (Equiv.swap j1 j2 (u x))
   rw [sw (ne xb ub) (ne xc uc), sw (ne xa ua) (ne xb ub)]
private lemma c3_s3 (tp) {w s1 s2 a b c dm L M} (hc : checkStab3 (symOrbEval tp) w s1
 s2 a b c dm L M = true) {j1 j2} (h1 : j1 ≠ a) (h2 : j2 ≠ a) (h12 : j2 ≠ j1) :
 let fl := symConjW (s1 j1 ++ s2 (symOrbEval tp (symInvW (s1 j1)) j2)) w; (∀ x ∈ fl, (codeSh x).1 <
 dm) ∧ fl.length ≤ L ∧ (∀ s : Fin 3, s.1 < dm → shCount s fl ≤ M) ∧ ∀ i, symOrbEval tp fl i =
 (Equiv.swap a j1 * Equiv.swap j1 j2) i := by
 have hi l i : symOrbEval tp (symInvW l) (symOrbEval tp l i)=i :=
  symOrb_inj tp (by rw [symOrb_eval_eq, symOrb_eval_eq, symEval_inv])
 have ci y := beq_iff_eq.mp (List.all_eq_true.mp (rfl : ((List.finRange 36).all fun z =>
  codeInv (codeInv z) == z)=true) y (List.mem_finRange _))
 have r := c3_sb (k0 := 3) (fun l => ⟨symOrbEval tp l, symOrbEval tp (symInvW l), hi l,
  fun i => by simpa [symInvW, Function.comp_def, ci] using hi (symInvW l) i⟩)
  (fun _ _ _ => rfl) (fun _ _ => Equiv.ext fun _ =>
  List.foldr_append) (fun _ => Equiv.ext fun _ => rfl) (fun x _ => (codeSh x).2)
  (fun _ x _ => (codeSh x).2)
  (fun _ x _ => (codeSh x).2) hc h1 h2 h12
 exact ⟨r.1, r.2.1, r.2.2.1, fun i => congrArg (· i) r.2.2.2⟩
private lemma list_countP_eq_card {k : ℕ} (p : Fin k → Bool) : (Finset.univ.filter fun x : Fin k =>
 p x = true).card = (List.finRange k).countP p := by
 rw [Finset.card_filter];change ((List.finRange k).map _).sum=_
 induction List.finRange k with
 | nil => rfl
 | cons a l ih => cases h : p a <;> simp only [List.map_cons,List.sum_cons,List.countP_cons,h,
  ite_true,ite_false,Bool.false_eq_true,ih] <;> omega
private lemma c3_pi {n} (hn : 2 ≤ n) (x) : parVec hn x⁻¹ = parVec hn x :=
 funext fun r => by
  have := parVec_mul hn x x⁻¹ r; rw [mul_inv_cancel, parVec_one] at this; revert this
  cases parVec hn x r <;> cases parVec hn x⁻¹ r <;> simp
private lemma parVec_rot_symConjW {n : ℕ} (hn : 2 ≤ n) (shMap : Fin 3 → Fin (n / 2)) (ρ : Fin 24) (u
 bw : List (Fin 36)) (he : ∀ sh : Fin 3, Even (shCount sh bw)) (g : RubikGroup n) (hg : g.1 =
 cubeRot n ρ * realizeWord n shMap (symConjW u bw) * (cubeRot n ρ)⁻¹) : parVec hn g = fun _ => false
 := by
 let cj {y} (h : y ∈ RubikGroup n) : RubikGroup n:=⟨_,cubeRot_norm_rubik hn ρ h⟩
 let S : Subgroup (Equiv.Perm (Sticker n)) :=
  {carrier:={y | ∃ h,parVec hn (cj h)=parVec hn ⟨y,h⟩}
   one_mem' := ⟨one_mem _,congrArg (parVec hn) (Subtype.ext (by simp [cj]))⟩
   mul_mem' := fun ⟨a,u⟩ ⟨b,v⟩ => ⟨mul_mem a b,funext fun r => by
    rw [show cj (mul_mem a b)=cj a*cj b from Subtype.ext (by simp [cj,mul_assoc]),
     parVec_mul,u,v, ← parVec_mul];rfl⟩
   inv_mem' := fun ⟨a,u⟩ => ⟨inv_mem a,by
    rw [show cj (inv_mem a)=(cj a)⁻¹ from Subtype.ext (by simp [cj,mul_inv_rev,mul_assoc]),
     c3_pi,u, ← c3_pi];rfl⟩}
 obtain ⟨_,hr⟩ : realizeWord n shMap (symConjW u bw) ∈ S :=
  ((singmaster_generators_and_group_coincidence n hn).2.2.2.2.2.2.2.1 ▸
   Subgroup.closure_le (K:=S).mpr fun z hz => by
    rcases qtmMove_surj n hz with ⟨t,m,rfl⟩
    exact ⟨qtmMove_mem_rubik n t m,by rw [show cj (qtmMove_mem_rubik n t m) =
     ⟨_,qtmMove_mem_rubik n t (so3ConjLoc ρ m)⟩ from Subtype.ext (cubeRot_conj_qtm n ρ t m),
     parVec_qtm,parVec_qtm]⟩)
   (realizeWord_mem_rubik n _ _)
 let rM:=realizeWord_mem_rubik n shMap;rw [show g=cj (rM _) from Subtype.ext hg,hr]
 have hrc l r : parVec hn ⟨realizeWord n shMap l,rM l⟩ r =
  (∑ s : Fin 3,if r=shMap s then shCount s l else 0).bodd:=by
  induction l with
  | nil => exact (congrFun (parVec_one hn) r).trans (by simp [shCount])
  | cons c l ih =>
   refine (parVec_mul hn ⟨_,qtmMove_mem_rubik n (shMap (codeSh c)) (codeLoc c)⟩
    ⟨_,rM l⟩ r).trans ?_
   have es : (∑ s,if r=shMap s then shCount s (c :: l) else 0) =
    (if r=shMap (codeSh c) then 1 else 0) + ∑ s,if r=shMap s then shCount s l else 0 :=
    by
    simp only [shCount,List.filter_cons,Fin.sum_univ_three];generalize codeSh c=s
    fin_cases s <;> dsimp <;> split_ifs <;> omega
   rw [parVec_qtm,ih,es,Nat.bodd_add];dsimp only;split_ifs <;> simp
 ext r;have ev s : (if r=shMap s then shCount s (symConjW u bw) else 0).bodd=false:=by
  split_ifs
  · rcases he s with ⟨t,_⟩;rw [show shCount s _=(shCount s u+t)+(shCount s u+t) by
     simp only [symConjW,shCount_append,shCount_inv];omega,Nat.bodd_add,Bool.xor_self]
  · rfl
 simp [hrc,Fin.sum_univ_three,Nat.bodd_add,ev]
private lemma c3_fx {n k} (hn : 2 ≤ n) (p : _ →* Equiv.Perm (Fin k)) (hr : ∀ r x, p
 x = 1 → p ⟨_, cubeRot_norm_rubik hn r x.2⟩ = 1) {sh u w r} {g : RubikGroup n} (hg : g.1 = cubeRot n
 r * realizeWord n sh (symConjW u w) * (cubeRot n r)⁻¹) (hw : p ⟨realizeWord n sh w,
 realizeWord_mem_rubik n sh w⟩ = 1) : p g = 1 := by
 let m:=realizeWord_mem_rubik n sh
 rw [show g=⟨_,cubeRot_norm_rubik hn r (m _)⟩ from Subtype.ext hg];refine hr r ⟨_,m _⟩ ?_
 rw [show (⟨_,m (symConjW u w)⟩ : RubikGroup n)=⟨_,m u⟩*⟨_,m w⟩*⟨_,m u⟩⁻¹ from
  Subtype.ext (by simp [symConjW,realizeWord_append,realizeWord_inv,mul_assoc]),
  map_mul,map_mul,hw,mul_one,map_inv,mul_inv_cancel]
private lemma c3_r1 {n} (hn : 2 ≤ n) (tp) (ho : tp = 3 → Odd n) (r s)
 (hr : 1 ≤ r.1) (hs : tp = 0 → r.1 < s.1) (t) (x) (hx : symOrbHom hn tp ho r
 s hr hs x = 1) : symOrbHom hn tp ho r s hr hs ⟨_, cubeRot_norm_rubik hn t x.2⟩ = 1 := by
 rcases cubeRot_symOrbEmb hn tp ho r s hr hs t with ⟨p,_,hp⟩
 refine Equiv.ext fun i => symOrbEmb_inj hn tp ho r s hr hs ?_
 rw [← symOrbHom_apply];change cubeRot n t (x.1 ((cubeRot n t)⁻¹ _))=_
 rw [Equiv.Perm.inv_eq_iff_eq.mpr ((hp (p⁻¹ i)).trans (by simp)).symm,
  symOrbHom_apply hn tp ho r s hr hs x,hx];simp [hp]
private lemma corFix_of_one {n : ℕ} (hn : 2 ≤ n) (x : RubikGroup n) : (corCubHom hn x = 1 ∧ corTw hn
 x = 0) ↔ ∀ u o, x.1 (corEmb hn u o) = corEmb hn u o :=
 ⟨fun ⟨a, b⟩ _ _ => by simp [(corTw_spec hn x).2, a, b], fun h =>
  have e u := Prod.mk.inj (corEmb_inj hn (((corTw_spec hn x).2 u 0).symm.trans (h u 0)))
  ⟨Equiv.ext fun u => (e u).1, funext fun u => by simpa using (e u).2⟩⟩
private lemma c3_p0 {n} (hn : 2 ≤ n) (g) (hc : ∀ u o, g.1 (corEmb hn u o) =
 corEmb hn u o) (hw : ∀ (r : Fin (n / 2)) (u : 1 ≤ r.1), symOrbHom hn 1 (by simp) r r u (by simp)
 g = 1) : parVec hn g = fun _ => false := funext fun r => by
 unfold parVec; split_ifs
 exacts [by rw [((corFix_of_one hn g).mpr hc).1]; rfl, by rw [hw r (by omega)]; rfl]
private lemma c3_m1 {n} (hn : 2 ≤ n) (ho : Odd n) (x) : (midCubHom hn ho x =
 1 ∧ midFl hn ho x = fun _ => false) ↔ ∀ u b, x.1 (midEmb hn ho u b) = midEmb hn ho u b :=
 ⟨fun ⟨a, b⟩ _ _ => by simp [(midFl_spec hn ho x).2, a, b], fun h =>
  have e u := Prod.mk.inj (midEmb_inj hn ho (((midFl_spec hn ho x).2 u false).symm.trans
   (h u false)))
  ⟨Equiv.ext fun u => (e u).1, funext fun u => (Bool.false_xor _).symm.trans (e u).2⟩⟩
private lemma c3_cx {a} (f g : Equiv.Perm a) {x y} (e : f⁻¹ x = y) (h : g y = y) :
 (f * g * f⁻¹) x = x := by
 rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,e,h, ← e];exact f.apply_symm_apply x
private lemma c3_cr {n} (hn : 2 ≤ n) {sh u w r g} (hg : g = cubeRot n r * realizeWord n sh
 (symConjW u w) * (cubeRot n r)⁻¹) (h : ∀ v o, realizeWord n sh w (corEmb hn v o) = corEmb hn v o)
 (v o) : g (corEmb hn v o) = corEmb hn v o := by
 rcases cubeRot_cor_cocycle hn (so3Inv r) with ⟨p,d,_,er⟩
 rw [hg,symConjW,realizeWord_append,realizeWord_append,realizeWord_inv]
 exact c3_cx _ _ (cubeRot_inv n r ▸ er v o) (c3_cx _ _
  ((corTw_spec hn ⟨_,inv_mem (realizeWord_mem_rubik n sh u)⟩).2 (p v) (o+d v)) (h _ _))
private lemma c3_md {n} (hn : 2 ≤ n) (ho : Odd n) {sh u w r g} (hg : g = cubeRot n r *
 realizeWord n sh (symConjW u w) * (cubeRot n r)⁻¹) (h : ∀ v b, realizeWord n sh w (midEmb hn ho v
 b) = midEmb hn ho v b) (v b) : g (midEmb hn ho v b) = midEmb hn ho v b := by
 rcases cubeRot_mid_cocycle hn ho (so3Inv r) with ⟨p,d,_,er⟩
 rw [hg,symConjW,realizeWord_append,realizeWord_append,realizeWord_inv]
 exact c3_cx _ _ (cubeRot_inv n r ▸ er v b) (c3_cx _ _
  ((midFl_spec hn ho ⟨_,inv_mem (realizeWord_mem_rubik n sh u)⟩).2 (p v) (xor b (d v))) (h _ _))
private def c3_sc {n} (sh : Fin 3 → Fin (n / 2)) (k) (r : Fin (n / 2)) :=
 if 2 ≤ k ∧ r = sh 1 then 3 else if 3 ≤ k ∧ r = sh 2 then 2 else 1
private lemma c3_pf {n} (hn : 2 ≤ n) (sh : Fin 3 → Fin (n / 2)) (k) (h1 : 2 ≤ k → 1 ≤ (sh
 1).1) (h2 : 3 ≤ k → (sh 1).1 < (sh 2).1) : ptFCode n sh k n = 10 ∧ ptFCode n sh k (n - 1) = 9 ∧
 ptFCode n sh k 0 = 5 ∧ ∀ r : Fin (n / 2), 1 ≤ r.1 → ptFCode n sh k (depthVal n r.1) = if 2 ≤ k ∧ r
 = sh 1 then 8 else if 3 ≤ k ∧ r = sh 2 then 7 else 6 := by
 have bd (s : Fin (n / 2)) (_ : 1 ≤ s.1) : 0 < depthVal n s.1 ∧ depthVal n s.1 < n - 1:=by
  have:=s.2;unfold depthVal;omega
 have b2 (h : 3 ≤ k):=bd _ ((h1 (by omega)).trans (h2 h).le)
 refine ⟨if_pos rfl, ?_, ?_,fun r hr => ?_⟩ <;> unfold ptFCode
 · rw [if_neg (by omega),if_neg (by omega),if_pos rfl]
 · (repeat rw [if_neg (by omega)]);rw [if_neg fun a => by have:=bd _ (h1 a.1);omega,
    if_neg fun a => by have:=bd _ (h1 a.1);omega,if_neg fun a => by have:=b2 a.1;omega,
    if_neg fun a => by have:=b2 a.1;omega,if_pos rfl]
 · have:=bd r hr;(repeat rw [if_neg (by omega)]);rw [if_neg fun a : _ ∧ _ = -_ => by
    have:=bd _ (h1 a.1);omega,if_neg fun a : _ ∧ _ = -_ => by have:=b2 a.1;omega,
    if_neg this.1.ne', if_pos this.1]
   simp only [show ∀ s : Fin _,depthVal n r.1=depthVal n s.1 ↔ r=s from
    fun _ => ⟨fun h => Fin.ext (by unfold depthVal at h;omega),(· ▸ rfl)⟩]
private lemma c3_fn {n} (hn : 2 ≤ n) (sh : Fin 3 → Fin (n / 2)) (k) (h1 : 2 ≤ k → 1 ≤ (sh
 1).1) (h2 : 3 ≤ k → (sh 1).1 < (sh 2).1) (x : ℤ) : fAbs (ptFCode n sh k (-x)) = fAbs (ptFCode n sh
 k x) := by
 rw [ptFCode_neg hn sh k h1 h2];dsimp only [fAbs];split_ifs <;> omega
private def c3_pt (u v : ℤ) (p : ℤ × ℤ × ℤ) :=
 let ok x y z := |x| == 4 && ((|y| == u && |z| == v) || (|y| == v && |z| == u))
 ok p.1 p.2.1 p.2.2 || ok p.2.1 p.1 p.2.2 || ok p.2.2 p.1 p.2.1
private abbrev c3_tc {n} (sh : Fin 3 → Fin (n / 2)) (k) (t : Fin 4) (r s : Fin (n / 2)) :=
 if t = 0 then c3_sc sh k s else if t = 1 then 4 else if t = 2 then c3_sc sh k r else 0
private lemma c3_po : (∀ u o, c3_pt 3 3 (corSymPt u o) = true) ∧ (∀ u b, c3_pt 0 3 (midSymPt u b)
 = true) ∧ ∀ (t : Fin 4) i, c3_pt 2 (match t.1 with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0)
 (symOrb t i) = true := by
 have g t v (h : ((List.finRange 24).all fun j => c3_pt 2 v (symOrb t j))=true) i :=
  List.all_eq_true.mp h i (List.mem_finRange i)
 refine ⟨fun u o => by fin_cases u <;> fin_cases o <;> rfl,
  fun u b => by fin_cases u <;> cases b <;> rfl,fun t i => ?_⟩
 fin_cases t;exacts [g 0 1 rfl i,g 1 3 rfl i,g 2 2 rfl i,g 3 0 rfl i]
private lemma c3_ft {u v a b} {p : _ × _ × _} {c : _ × _ × _} (g : ℤ → ℕ)
 (h1 : fAbs c.1 = g p.1) (h2 : fAbs c.2.1 = g p.2.1) (h3 : fAbs c.2.2 = g p.2.2)
 (hg : ∀ z, g z = g |z|) (h4 : g 4 = 5) (ha : g u = a) (hb : g v = b) (hp : c3_pt u v p = true) :
 isFType a b c = true := by
 have o {x y z} (h : (|x| == 4 && (|y| == u && |z| == v || |y| == v && |z| == u))=true) :
  ((g x == 5) && ((g y == a && g z == b) || (g y == b && g z == a)))=true:=by
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h ⊢; rw [hg x,hg y,hg z,h.1,h4]
  exact ⟨rfl,h.2.imp (fun ⟨d,e⟩ => ⟨d ▸ ha,e ▸ hb⟩) fun ⟨d,e⟩ => ⟨d ▸ hb,e ▸ ha⟩⟩
 simp only [c3_pt,isFType,h1,h2,h3,Bool.or_eq_true] at hp ⊢
 exact hp.imp (fun h => h.imp o o) o
private lemma c3_sf {n} (hn : 2 ≤ n) (sh : Fin 3 → Fin (n / 2)) (k) (h1 : 2 ≤ k → 1 ≤
 (sh 1).1) (h2 : 3 ≤ k → (sh 1).1 < (sh 2).1) :
 let sc (s : Sticker n) := (ptFCode n sh k (s.1 0), ptFCode n sh k (s.1 1), ptFCode n sh k (s.1 2))
 (∀ u o, isFType 4 4 (sc (corEmb hn u o)) = true) ∧ (∀ ho u b, isFType 0 4 (sc (midEmb hn ho u b))
 = true) ∧ ∀ tp ho r s hr hs i, isFType (c3_sc sh k r) (c3_tc sh k tp r s)
  (sc (symOrbEmb hn tp ho r s hr hs i)) = true := by
 rcases c3_pf hn sh k h1 h2 with ⟨e10, e9, e5, er⟩; have hn' := c3_fn hn sh k h1 h2
 dsimp only; generalize ptFCode n sh k=pf at e10 e9 e5 er hn' ⊢
 let g m z := fAbs (pf (embVal n m z))
 have ap {m u v a b p} {st : Sticker n} (e : st.1=embSymPt n m p) (ha : g m u=a)
  (hb : g m v=b) (hp : c3_pt u v p=true) :
  isFType a b (pf (st.1 0), pf (st.1 1), pf (st.1 2))=true :=
  let q j := congrArg (fun x => fAbs (pf x)) (congrFun e j)
  c3_ft (g m) (q 0) (q 1) (q 2) (fun z => (le_total 0 z).elim (fun h => by rw [abs_of_nonneg h])
   fun h => by dsimp only [g]; rw [abs_of_nonpos h, embVal_neg, hn'])
   (by simp [g, embVal, e10, fAbs]) ha hb hp
 have f3 m : g m 3=4 := by simp [g, embVal, e9, fAbs]
 have f0 m : g m 0=0 := by simp [g, embVal, e5, fAbs]
 let s0 : Fin 3 → Fin (n / 2) := fun _ => ⟨0, by omega⟩
 refine ⟨fun u o => ap (m := s0) rfl (f3 s0) (f3 s0) (c3_po.1 u ⟨o.val, o.val_lt⟩),
  fun _ u b => ap (m := s0) rfl (f0 s0) (f3 s0) (c3_po.2.1 u b), fun tp ho r s hr hs i => ?_⟩
 have fm {u} (hu : 1 ≤ u.1) : fAbs (pf (depthVal n u.1))=c3_sc sh k u := by
  rw [er u hu]; unfold c3_sc; split_ifs <;> simp [fAbs]
 have f2 : g (mkShMap hn r s) 2=c3_sc sh k r := by simp [g, embVal, mkShMap, fm hr]
 have ok := c3_po.2.2 tp i; generalize h0 : symOrbEmb hn tp ho r s hr hs i=st
 have es : st.1=embSymPt n (mkShMap hn r s) (symOrb tp i) := h0 ▸ rfl; clear h0 ho
 rcases tp with ⟨_ | _ | _ | _ | _, _⟩
 exacts [ap es f2 ((congrArg (fun x => fAbs (pf x)) (rfl : embVal _ _ 1=_)).trans
  (fm (u := s) (by have := hs (Fin.ext rfl); omega))) ok,
  ap es f2 (f3 _) ok, ap es f2 f2 ok, ap es f2 (f0 _) ok, by omega]
private lemma base_words_pure_op {n : ℕ} (hn : 2 ≤ n) (bO bX bW bP bMf bM3 : List (Fin 36)) (hO :
 wObl = bO) (hX : wX = bX) (hW : wWing = bW) (hP : wPlus = bP) (hMf : wMidf = bMf) (hM3 : wMid3 =
 bM3) : (∀ (r s : Fin (n / 2)), 1 ≤ r.1 → r.1 < s.1 → let g : RubikGroup n := ⟨realizeWord n
 (mkShMap hn r s) bO, realizeWord_mem_rubik n _ _⟩
 (∀ u o, g.1 (corEmb hn u o) = corEmb hn u o) ∧ (∀ hodd u b, g.1 (midEmb hn hodd u b) = midEmb hn
 hodd u b) ∧ (∀ (r' : Fin (n / 2)) (hr' : 1 ≤ r'.1), symOrbHom hn 1 (by rintro ⟨⟩) r' r' hr' (by
 rintro ⟨⟩) g = 1 ∧ symOrbHom hn 2 (by rintro ⟨⟩) r' r' hr' (by rintro ⟨⟩) g = 1 ∧ ∀ hodd,
 symOrbHom hn 3 (fun _ => hodd) r' r' hr' (by rintro ⟨⟩) g = 1) ∧ (∀ (r' s' : Fin (n / 2)) (hr' : 1
 ≤ r'.1) (hrs' : r'.1 < s'.1), ((r', s') ≠ (r, s) → symOrbHom hn 0 (by rintro ⟨⟩) r' s' hr' (fun _
 => hrs') g = 1) ∧ oblNegHom hn r' s' hr' hrs' g = 1)) ∧ (∀ (r : Fin (n / 2)), 1 ≤ r.1 →
 let gx : RubikGroup n := ⟨realizeWord n (mkShMap hn r r) bX, realizeWord_mem_rubik n _ _⟩
 (∀ u o, gx.1 (corEmb hn u o) = corEmb hn u o) ∧ (∀ hodd u b, gx.1 (midEmb hn hodd u b) = midEmb hn
 hodd u b) ∧ (∀ (r' : Fin (n / 2)) (hr' : 1 ≤ r'.1), symOrbHom hn 1 (by rintro ⟨⟩) r' r' hr' (by
 rintro ⟨⟩) gx = 1 ∧ (r' ≠ r → symOrbHom hn 2 (by rintro ⟨⟩) r' r' hr' (by rintro ⟨⟩) gx = 1) ∧ ∀
 hodd, symOrbHom hn 3 (fun _ => hodd) r' r' hr' (by rintro ⟨⟩) gx = 1)) ∧ (∀ (r : Fin (n / 2)), 1 ≤
 r.1 → let gw : RubikGroup n := ⟨realizeWord n (mkShMap hn r r) bW, realizeWord_mem_rubik n _ _⟩
 (∀ u o, gw.1 (corEmb hn u o) = corEmb hn u o) ∧ (∀ hodd u b, gw.1 (midEmb hn hodd u b) = midEmb hn
 hodd u b) ∧ (∀ (r' : Fin (n / 2)) (hr' : 1 ≤ r'.1), (r' ≠ r → symOrbHom hn 1 (by rintro ⟨⟩) r' r'
 hr' (by rintro ⟨⟩) gw = 1) ∧ ∀ hodd, symOrbHom hn 3 (fun _ => hodd) r' r' hr' (by rintro ⟨⟩) gw =
 1)) ∧ (∀ (hodd : Odd n) (r : Fin (n / 2)), 1 ≤ r.1 → let gp : RubikGroup n := ⟨realizeWord n
 (mkShMap hn r r) bP, realizeWord_mem_rubik n _ _⟩
 (∀ u o, gp.1 (corEmb hn u o) = corEmb hn u o) ∧ (∀ u b, gp.1 (midEmb hn hodd u b) = midEmb hn hodd
 u b) ∧ (∀ (r' : Fin (n / 2)) (hr' : 1 ≤ r'.1), r' ≠ r → symOrbHom hn 3 (fun _ => hodd) r' r' hr'
 (by rintro ⟨⟩) gp = 1)) ∧ (∀ (u : Fin 8) (o : ZMod 3), let sh0 : Fin 3 → Fin (n / 2) := fun _ =>
 ⟨0, by omega⟩
 realizeWord n sh0 bMf (corEmb hn u o) = corEmb hn u o ∧ realizeWord n sh0 bM3 (corEmb hn u o) =
 corEmb hn u o) := by
 let mS:=mkShMap hn
 have C {w b : List (Fin 36)} (k) (e : w=b) (h : (w.all fun c => Nat.ble ((codeSh c).1+1) k) =
  true) : ∀ c ∈ b,(codeSh c).1 < k:=e ▸ fun c m => Nat.lt_of_succ_le (Nat.ble_eq.mp
  (List.all_eq_true.mp h c m))
 have wO:=C 3 hO rfl;have pO:=hO ▸ wObl_purity;have wX' := C 2 hX rfl
 have pX:=hX ▸ wX_purity;have wW:=C 2 hW rfl;have pW:=hW ▸ wWing_purity
 have wP:=C 2 hP rfl;have pP:=hP ▸ wPlus_purity
 have wMf:=C 1 hMf rfl;have pMf:=hMf ▸ wMidf_purity;have wM3:=C 1 hM3 rfl
 have pM3:=hM3 ▸ wMid3_purity;clear C hO hX hW hP hMf hM3
 have F {a b u v c} (_ : u ≠ 5 ∧ v ≠ 5 ∧ ¬(a=u ∧ b=v) ∧ ¬(a=v ∧ b=u))
  (m : isFType a b c=true) : isFType u v c=false:=Bool.eq_false_iff.mpr <| by
  simp only [ne_eq,isFType,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at m ⊢; omega
 have O {a b c} (h : ¬(a=3 ∧ b=2) ∧ ¬(a=2 ∧ b=3)) (G : isFType a b c=true) :
  isFOblPos c=false:=Bool.eq_false_iff.mpr fun o => by
  simp only [isFOblPos,isFType,fAbs,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at o G;omega
 have K sh k (h0 : (sh 0).1=0) (h1 : 2 ≤ k → 1 ≤ (sh 1).1) (h2 : 3 ≤ k → (sh 1).1 < (sh 2).1)
  bw hw sk hp : _ ∧ _ ∧ _ ∧ _ :=
  let ⟨fc,fm,fs⟩:=c3_sf hn sh k h1 h2
  let fx:=ftagPurity_fixes hn sh k h0 h1 h2 bw hw sk hp
  ⟨fx,fun (h : ∀ {c},isFType 4 4 c=true → sk c=false) u o => fx _ (h (fc u o)),
   fun (h : ∀ {c},isFType 0 4 c=true → sk c=false) ho u b => fx _ (h (fm ho u b)),
   fun tp ho r' s' hr'
    (hs' : tp=0 → r'.1 < s'.1)
    (h : ∀ {c},isFType (c3_sc sh k r') (c3_tc sh k tp r' s') c=true → sk c=false) =>
    (Equiv.ext fun i => symOrbEmb_inj hn tp ho r' s' hr' hs'
     ((symOrbHom_apply hn tp ho r' s' hr' hs' ⟨_,realizeWord_mem_rubik n sh bw⟩ i).symm.trans
      (fx _ (h (fs tp ho r' s' hr' hs' i)))) : symOrbHom hn tp ho r' s' hr' hs' _=1)⟩
 have B {r r' : Fin (n / 2)} (h : r' ≠ r) : c3_sc (mS r r) 2 r' ≠ 3:=by
  simp [c3_sc,mS,mkShMap,h]
 have hob {r s u v : Fin (n / 2)} (_ : r.1 < s.1) (_ : u.1 < v.1) (ne : (u,v) ≠ (r,s)) :
  let m:=c3_sc (mS r s) 3; ¬(m u=3 ∧ m v=2) ∧ ¬(m u=2 ∧ m v=3):=by
  have e x : c3_sc (mS r s) 3 x=if x=r then 3 else if x=s then 2 else 1:=by
   simp [c3_sc,mS,mkShMap]
  dsimp only;rw [e u,e v];refine ⟨fun ⟨a,b⟩ => ne (Prod.ext ?_ ?_),fun ⟨a,b⟩ => ?_⟩
  · split_ifs at a <;> first | assumption | omega
  · split_ifs at b <;> first | assumption | omega
  · split_ifs at a b <;> subst_vars <;> omega
 refine ⟨fun r s hr hs => ?_,fun r hr => ?_,fun r hr => ?_,fun ho r hr => ?_,fun u o => ?_⟩
 · rcases K (mS r s) 3 rfl (fun _ => hr) (fun _ => hs) bO wO isFOblPos pO with
    ⟨fx,qc,qm,qs⟩
   refine ⟨qc (O (by omega)),qm (O (by omega)),fun r' hr' =>
    ⟨qs 1 _ r' r' hr' _ (O (by simp [c3_tc])),qs 2 _ r' r' hr' _ (O (by simp [c3_tc];omega)),
     fun _ => qs 3 _ r' r' hr' _ (O (by simp [c3_tc]))⟩,fun r' s' hr' hs' =>
    ⟨fun h => qs 0 _ r' s' hr' _ (O (hob hs hs' h)),Equiv.ext fun i => oblNegEmb_inj hn r' s'
     hr' hs' ((oblNegHom_apply hn r' s' hr' hs' _ i).symm.trans (fx _ ?_))⟩⟩
   by_cases he : (r', s')=(r,s)
   · rcases Prod.mk.inj he with ⟨rfl,rfl⟩;set sh:=mS r' s'
     rcases c3_pf hn sh 3 (fun _ => hr') (fun _ => hs') with ⟨h4,_,_,hv⟩
     let E (v : ℤ) : Fin 11:=if v=4 then 10 else if v = -4 then 0 else if v=2 then 8
      else if v = -2 then 2 else if v=1 then 7 else 3
     let D (v : ℤ):=v == 4 || v == 2 || v == 1 || v == -4 || v == -2 || v == -1
     have H v (m : D v=true) : ptFCode n sh 3 (embVal n sh v)=E v:=by
      simp only [D,Bool.or_eq_true,beq_iff_eq] at m
      rcases m with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;>
       simp [embVal,sh,mS,mkShMap,E,ptFCode_neg hn sh 3 (fun _ => hr')
        (fun _ => hs'),h4,hv r' hr', hv s' (by omega),show s' ≠ r' by intro e;omega]
     have G : ((List.finRange 24).all fun j => let p:=symOrb 0 j
      D p.1 && D p.2.1 && D (-p.2.2) && !isFOblPos (E p.1,E p.2.1,E (-p.2.2)))=true :=
      rfl
     simp only [List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true,
      Bool.not_eq_true'] at G;rcases G i with ⟨⟨⟨m1,m2⟩,m3⟩,fl⟩;let p:=symOrb 0 i
     change isFOblPos (ptFCode n sh 3 (embVal n sh p.1),ptFCode n sh 3 (embVal n sh p.2.1),
      ptFCode n sh 3 (-embVal n sh p.2.2))=false
     rw [← embVal_neg,H _ m1,H _ m2,H _ m3,fl]
   · have sf:=(c3_sf hn (mS r s) 3 (fun _ => hr) (fun _ => hs)).2.2 0
      (by rintro ⟨⟩) r' s' hr' (fun _ => hs') i
     have ec {a b x y z w} (e : fAbs z=fAbs w) : isFType a b (x,y,z)=isFType a b (x,y,w) :=
      by simp only [isFType,e]
     exact O (hob hs hs' he) ((ec (c3_fn hn (mS r s) 3 (fun _ => hr) (fun _ => hs)
      (embVal n (mS r' s') (symOrb 0 i).2.2))).trans sf)
 all_goals let J r (hr : 1 ≤ r.1):=K (mS r r) 2 rfl (fun _ => hr) (by omega)
 · rcases J r hr bX wX' _ pX with ⟨_,qc,qm,qs⟩
   exact ⟨qc (F (by omega)),qm (F (by omega)),fun s hs =>
    ⟨qs 1 _ s s hs _ (F (by simp [c3_tc])),fun h => qs 2 _ s s hs _ (F (by simp [B h])),
     fun _ => qs 3 _ s s hs _ (F (by simp [c3_tc]))⟩⟩
 · rcases J r hr bW wW _ pW with ⟨_,qc,qm,qs⟩
   exact ⟨qc (F (by omega)),qm (F (by omega)),fun s hs =>
    ⟨fun h => qs 1 _ s s hs _ (F (by simp [c3_tc,B h])),
     fun _ => qs 3 _ s s hs _ (F (by simp [c3_tc]))⟩⟩
 · rcases J r hr bP wP _ pP with ⟨_,qc,qm,qs⟩
   have L {a b c} (_ : a ≠ 3 ∧ b ≠ 3) (m : isFType a b c=true) : (isFType 0 3 c || isFType 1 3 c
    || isFType 2 3 c || isFType 3 3 c || isFType 3 4 c)=false:=by
    simp only [Bool.or_eq_false_iff];exact ⟨⟨⟨⟨F (by omega) m,F (by omega) m⟩,
     F (by omega) m⟩,F (by omega) m⟩,F (by omega) m⟩
   exact ⟨qc (L (by omega)),qm (L (by omega)) ho,
    fun r' hr' h => qs 3 _ r' r' hr' _ (L ⟨B h,by simp [c3_tc]⟩)⟩
 · have q w d s p:=(K (fun _ => ⟨0,by omega⟩) 1 rfl (by omega) (by omega) w d s p).2.1
   exact ⟨q bMf wMf _ pMf (fun m => by simp only [Bool.or_eq_false_iff];exact
    ⟨⟨⟨F (by omega) m,F (by omega) m⟩,F (by omega) m⟩,F (by omega) m⟩) u o,
    q bM3 wM3 _ pM3 (fun m => by simp [m]) u o⟩
private def mkNormSub {n : ℕ} (P : RubikGroup n → Prop) (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a *
 b)) (hinv : ∀ a, P a → P a⁻¹) (hconj : ∀ g a, P a → P (g⁻¹ * a * g)) : {K : Subgroup (Equiv.Perm
 (Sticker n)) // K ≤ RubikGroup n ∧ (∀ g ∈ RubikGroup n, ∀ k ∈ K, g⁻¹ * k * g ∈ K) ∧ ∀ x, x ∈ K ↔ ∃
 hx : x ∈ RubikGroup n, P ⟨x, hx⟩} :=
 ⟨{ carrier := {x | ∃ hx : x ∈ RubikGroup n, P ⟨x, hx⟩}
    one_mem' := ⟨one_mem _, h1⟩
    mul_mem' := fun ⟨ha, pa⟩ ⟨hb, pb⟩ => ⟨mul_mem ha hb, hmul _ _ pa pb⟩
    inv_mem' := fun ⟨ha, pa⟩ => ⟨inv_mem ha, hinv _ pa⟩ }, fun _ ⟨hx, _⟩ => hx,
  fun g hg k ⟨hk, pk⟩ =>
  ⟨mul_mem (mul_mem (inv_mem hg) hk) hg, hconj ⟨g, hg⟩ ⟨k, hk⟩ pk⟩, fun _ => Iff.rfl⟩
private def c3_kr {n k} (K : Subgroup _) (hG : K ≤ RubikGroup n)
 (p : RubikGroup n →* Equiv.Perm (Fin k)) : Subgroup (Equiv.Perm (Sticker n)) where
 carrier := {x | ∃ h : x ∈ K, p ⟨x, hG h⟩ = 1}
 one_mem' := ⟨one_mem _, map_one _⟩
 mul_mem' := fun {x y} ⟨a, u⟩ ⟨b, v⟩ =>
  ⟨mul_mem a b, (p.map_mul ⟨x, hG a⟩ ⟨y, hG b⟩).trans (by simp [u, v])⟩
 inv_mem' := fun {x} ⟨a, u⟩ => ⟨inv_mem a, (p.map_inv ⟨x, hG a⟩).trans (by simp [u])⟩
private lemma c3_kn {n k} {K : Subgroup _} (hG : K ≤ RubikGroup n) (hN : ∀ g ∈ RubikGroup n,
 ∀ x ∈ K, g⁻¹ * x * g ∈ K) (p : _ →* Equiv.Perm (Fin k)) g (hg : g ∈ RubikGroup n) x
 (h : x ∈ c3_kr K hG p) : g⁻¹ * x * g ∈ c3_kr K hG p :=
 ⟨hN g hg x h.1, by change p (⟨g, hg⟩⁻¹ * ⟨x, hG h.1⟩ * ⟨g, hg⟩) = 1; simp [h.2]⟩
private lemma c3_mn {n c} {K : Subgroup _} {L1 L2 : ℝ} (h : ChainProp n K c L1) (le : L1 ≤ L2) :
 ChainProp n K c L2 := let ⟨a, b, c, d, e, g⟩ := h; ⟨a, b, c, d, e.trans le, fun G u K v f =>
 ⟨(g G u K v f).1, (g G u K v f).2.trans (mul_le_mul_of_nonneg_right le
  (qtmUnnormDir_nonneg n G f))⟩⟩
private lemma c3_bl {m} {g : ℝ} (hm : 2 ≤ m) (hf : m ≤ Nat.factorial 24) (h0 : 0 ≤ g)
 (hg : g ≤ 276) : (12 + 4 * Real.log m) * g ≤ (12 + 4 * Real.log (Nat.factorial 24)) * 276 :=
 mul_le_mul (by linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hf)]) hg h0
  (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr (Nat.factorial_pos 24))])
private lemma c3_cy {k} (p : Equiv.Perm (Fin k)) (a b c i) : p ((Equiv.swap a b *
 Equiv.swap b c) (p⁻¹ i)) = (Equiv.swap (p a) (p b) * Equiv.swap (p b) (p c)) i := by
 have s x y z : p (Equiv.swap x y z)=Equiv.swap (p x) (p y) (p z):=by
  simp only [Equiv.swap_apply_def,p.injective.eq_iff];split_ifs <;> rfl
 simp [Equiv.Perm.mul_apply,s]
private lemma c3_z2 (n) (x) : rhoZ n * (rhoZ n * x * (rhoZ n)⁻¹) *
 (rhoZ n)⁻¹ = x := by
 ext s;simp [Equiv.Perm.mul_apply,rhoZ,rhoZPt_invol]
private lemma c3_ze {n} (sh : Fin 3 → Fin (n / 2)) (p) :
 rhoZPt (embSymPt n sh p) = embSymPt n sh (rhoZSym p) :=
 funext fun a => by fin_cases a <;> [rfl; rfl; exact (embVal_neg n sh p.2.2).symm]
private lemma c3_sa {n} (hn : 2 ≤ n) (tp) (ho : tp = 3 → Odd n) (r s)
 (hr : 1 ≤ r.1) (hs : tp = 0 → r.1 < s.1) {fl t a b} (hd : ∀ c ∈ fl, (codeSh c).1 < if tp = 0 then
 3 else 2) (ev : ∀ i, symOrbEval tp fl i = (Equiv.swap 0 a * Equiv.swap a b) i) {p : Equiv.Perm
 (Fin 24)} (hp : ∀ i, cubeRot n t (symOrbEmb hn tp ho r s hr hs i) = symOrbEmb hn tp ho r s hr hs
 (p i)) : symOrbHom hn tp ho r s hr hs ⟨_, cubeRot_norm_rubik hn t (realizeWord_mem_rubik n
 (mkShMap hn r s) fl)⟩ = Equiv.swap (p 0) (p a) * Equiv.swap (p a) (p b) :=
 Equiv.ext fun i => symOrbEmb_inj hn tp ho r s hr hs <| (symOrbHom_apply ..).symm.trans <| by
  change cubeRot n t (realizeWord n _ fl ((cubeRot n t)⁻¹ _)) = _
  rw [Equiv.Perm.inv_eq_iff_eq.mpr ((hp (p⁻¹ i)).trans (by simp)).symm,
   symOrbEmb_word hn tp ho r s hr hs fl hd, ev, hp, c3_cy]
private lemma rubik_h24_step {n : ℕ} (hn : 2 ≤ n) :
 let d := n / 2
 let A24 : ℕ := Nat.factorial 24 / 2
 let bL : ℝ := (12 + 4 * Real.log ((Nat.factorial 24 : ℕ) : ℝ)) * 276
 ∀ (tp : Fin 4) (hodd : tp = 3 → Odd n) (r s : Fin d) (hr : 1 ≤ r.1) (hrs : tp = 0 → r.1 < s.1)
 (_ : tp ≠ 0 → s = r) (neg : Bool) (hneg : neg = true → tp = 0) {K₁ K₂ : Subgroup (Equiv.Perm
 (Sticker n))} {c₁ : ℕ} {L₁ : ℝ}, ChainProp n K₁ c₁ L₁ → K₁ ≤ K₂ → (h2G : K₂ ≤ RubikGroup n) →
 (∀ g ∈ RubikGroup n, ∀ k ∈ K₂, g⁻¹ * k * g ∈ K₂) →
 (let φ : RubikGroup n →* Equiv.Perm (Fin 24) :=
  if h : neg = true then oblNegHom hn r s hr (hrs (hneg h)) else symOrbHom hn tp hodd r s hr hrs
 (∀ x (hx : x ∈ K₂), parVec hn ⟨x, h2G hx⟩ = fun _ => false) → (∀ x (hx : x ∈ K₂), φ ⟨x, h2G hx⟩ =
 1 ↔ x ∈ K₁) → (∀ (u : List (Fin 36)) (ρ : Fin 24),
 let bw := match tp with | 0 => wObl | 1 => wWing | 2 => wX | 3 => wPlus
 let raw := cubeRot n ρ * realizeWord n (mkShMap hn r s) (symConjW u bw) * (cubeRot n ρ)⁻¹
 (if neg then rhoZ n * raw * (rhoZ n)⁻¹ else raw) ∈ K₂) → ChainProp n K₂ (c₁ * A24) (L₁ + bL)) :=
 by
 intro d A24 bL tp ho r s hr hs hsr ng hng K1 K2 c1 L1 h1 h12 h2G h2N P hp hkr hzK
 let bw := match tp with | 0 => wObl | 1 => wWing | 2 => wX | 3 => wPlus
 let s1 := match tp with | 0 => oblS1 | 1 => wingS1 | 2 => xS1 | 3 => plusS1
 let s2 := match tp with | 0 => oblS2 | 1 => wingS2 | 2 => xS2 | 3 => plusS2
 let dm := if tp = 0 then 3 else 2; let Lv := match tp with | 0 => 22 | 1 => 24 | 2 => 24 | 3 => 20
 let Mv := match tp with | 0 => 12 | 1 => 18 | 2 => 14 | 3 => 10
 let fl a b := symConjW (s1 a ++ s2 (symOrbEval tp (symInvW (s1 a)) b)) bw
 have sp : ∀ {a b : Fin 24}, a ≠ 0 → b ≠ 0 → b ≠ a → (∀ c ∈ fl a b, (codeSh c).1 < dm) ∧ (fl a
  b).length ≤ Lv ∧ (∀ x : Fin 3, x.1 < dm → shCount x (fl a b) ≤ Mv) ∧
   ∀ i, symOrbEval tp (fl a b) i = (Equiv.swap 0 a * Equiv.swap a b) i := fun a b c => by
  fin_cases tp; exacts [c3_s3 0 c3_ow.1 a b c, c3_s3 1 c3_ow.2 a b c,
   c3_s3 2 c3_xp.1 a b c, c3_s3 3 c3_xp.2 a b c]
 let rt := cubeRot_symOrbEmb hn tp ho r s hr hs
 let w0 a b t := cubeRot n t * realizeWord n (mkShMap hn r s) (fl a b) * (cubeRot n t)⁻¹
 have hLM : ((24 - 1 : ℕ) : ℝ) * Lv * Mv / 36 ≤ 276 := by fin_cases tp <;> norm_num [Lv, Mv]
 exact c3_mn (alt_step_extend (by omega) (by norm_num) h1 h12 h2G h2N P
  (fun x hx => by
   have e := all_orbits_even_of_parVec hn ⟨x, h2G hx⟩ (hp x hx)
   by_cases g : ng = true
   · cases hng g; simpa only [P, dif_pos g] using (e.2.2.2 r s hr (hs rfl)).2
   · simp only [P, dif_neg g]; fin_cases tp
     exacts [(e.2.2.2 r s hr (hs rfl)).1, hsr (by simp) ▸ (e.2.2.1 r hr).1,
      hsr (by simp) ▸ (e.2.2.1 r hr).2.1,
      hsr (by simp) ▸ (e.2.2.1 r hr).2.2 (ho rfl)])
  hkr 0 Lv Mv hLM (fun t => (rt t).choose) (fun a => by simp_rw [(rt _).choose_spec.1,
   Finset.filter_eq', Finset.mem_univ, ite_true, Finset.card_singleton])
  (fun a b t => if ng then rhoZ n * w0 a b t * (rhoZ n)⁻¹ else w0 a b t)
  (fun a b t _ _ _ => by
   have := hzK (s1 a ++ s2 (symOrbEval tp (symInvW (s1 a)) b)) t; fin_cases tp <;> exact this)
  (fun a b t u v w => by
   have ra := c3_sa hn tp ho r s hr hs (sp u v w).1 (sp u v w).2.2.2 (rt t).choose_spec.2
   cases ng
   · exact ra
   · cases hng rfl; exact (congrArg (symOrbHom hn 0 _ r s hr _)
      (Subtype.ext (c3_z2 n _))).trans ra)
  fun Gf hGf f a b u v w => by
   rcases sp u v w with ⟨hd, hl, hm, _⟩
   have si (x y : Fin 3) (hx : x.1 < dm) (hy : y.1 < dm)
    (e : mkShMap hn r s x = mkShMap hn r s y) : x = y := by
    have v := congrArg Fin.val e; fin_cases x <;> fin_cases y <;> simp only [mkShMap] at v <;>
     first | rfl | omega | (by_cases t : tp=0; · have := hs t; omega
                            · simp [dm, t] at hx hy)
   have wd g := so3_sum_edgeSqSum_word n hGf g (mkShMap hn r s) dm Lv Mv _ hd hl hm si
   cases ng; · simp only [Bool.false_eq_true, ite_false]; unfold qtmUnnormDir; linarith [wd f]
   let B x := rhoZ n*x*(rhoZ n)⁻¹; let f' g := f (B g)
   have mg {g} (h : g ∈ Gf) := (hGf _).mpr (rhoZ_norm_rubik hn ((hGf g).mp h))
   have C' x : edgeSqSum n Gf f (rhoZ n*x*(rhoZ n)⁻¹)=edgeSqSum n Gf f' x :=
    (Finset.sum_bij (fun g _ => B g) (fun _ => mg) (fun a _ b _ h => by
     dsimp only [B] at h; rw [← c3_z2 n a, h, c3_z2]) (fun g h => ⟨_, mg h, c3_z2 n g⟩)
     fun _ _ => by simp only [f', B, mul_assoc, inv_mul_cancel_left]).symm
   simp only [ite_true, C', show qtmUnnormDir n Gf f=qtmUnnormDir n Gf f' from congrArg
    (_ * ·) (Finset.sum_congr rfl fun t _ => (rhoZ_sum_edgeSqSum_qtm n Gf f t).symm.trans
     (by simp_rw [C']))]; unfold qtmUnnormDir; linarith [wd f'])
  (by
   have : 6 ≤ _ := Nat.factorial_le (by omega : 3 ≤ 24)
   have hb := c3_bl (m := Nat.factorial 24 / 2) (by omega) (Nat.div_le_self ..)
    (by positivity) hLM
   dsimp only [bL]; linarith)
private lemma c3_zs {n} (hn : 2 ≤ n) {w} (hm : w ∈ RubikGroup n) (tp)
 (ho : tp = 3 → Odd n) (ht : tp ≠ 0) (r) (hr : 1 ≤ r.1) (h1 : symOrbHom hn tp
 ho r r hr (fun h => absurd h ht) ⟨w, hm⟩ = 1) : symOrbHom hn tp ho r r hr (fun h => absurd h ht)
 ⟨_, rhoZ_norm_rubik hn hm⟩ = 1 := by
 let sw (z : ℤ):=if z=4 then 3 else if z = -4 then -3 else if z=3 then 4
  else if z = -3 then -4 else z
 have hc : ((List.finRange 4).all fun t => (t == 0) || (List.finRange 24).all fun i =>
  ((List.finRange 24).any fun j => rhoZSym (symOrb t i) == symOrb t j) || ((t == 1) &&
   (List.finRange 24).any fun j => let q:=symOrb 1 j
    let m (z : ℤ) := |z| == 4 || |z| == 3 || |z| == 2
    m q.1 && m q.2.1 && m q.2.2 &&
    (rhoZSym (symOrb 1 i) == (sw q.1,sw q.2.1,sw q.2.2))))=true:=rfl
 simp only [List.all_eq_true,List.any_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,
  Bool.and_eq_true,beq_iff_eq] at hc
 have f0 j:=(symOrbHom_apply hn tp ho r r hr (fun h => absurd h ht) ⟨w,hm⟩ j).trans (by rw [h1])
 refine Equiv.ext fun i => symOrbEmb_inj hn tp ho r r hr _ <| (symOrbHom_apply ..).symm.trans <|
  suffices h : w ((rhoZ n)⁻¹ _)=_ from (congrArg _ h).trans ((rhoZ n).apply_symm_apply _)
  ?_
 rcases (hc tp).resolve_left ht i with ⟨j,_,hj⟩ | ⟨rfl,j,_,⟨⟨⟨m1,m2⟩,m3⟩,hj⟩⟩
 all_goals let sh:=mkShMap hn r r
 · exact (show (rhoZ n)⁻¹ (symOrbEmb hn tp ho r r hr _ i)=symOrbEmb hn tp ho r r hr _ j from
    Subtype.ext ((c3_ze sh _).trans (congrArg (embSymPt n sh) hj))).symm ▸ f0 j
 · have hw (z : ℤ) (h : (|z| = 4 ∨ |z| = 3) ∨ |z| = 2) :
    embVal n sh (sw z)=wingSwapVal n (embVal n sh z):=by
    have:=r.2;rcases h with (h | h) | h <;> rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
    all_goals norm_num [sw,embVal,sh,mkShMap];dsimp only [wingSwapVal,depthVal]
    all_goals repeat rw [if_neg (by omega)]
    all_goals first | rfl | exact (if_pos (by omega)).symm | (rw [if_pos (by omega)];omega)
   let q:=symOrb 1 j
   have se : ((rhoZ n)⁻¹ (symOrbEmb hn 1 ho r r hr (by simp) i)).1 =
    fun a => wingSwapVal n (embSymPt n sh q a) :=
    (c3_ze sh _).trans ((congrArg (embSymPt n sh) hj).trans (funext fun a => by
     fin_cases a;exacts [hw q.1 m1,hw q.2.1 m2,hw q.2.2 m3]))
   have wc:=wingSwap_comm_rubik hn r hr hm j
   refine Subtype.ext ((congrArg (fun s => (w s).1) (Subtype.ext se)).trans (wc.trans ?_))
   have fj : w (symOrbEmb hn 1 _ r r hr _ j)=_:=f0 j;rw [fj];exact se.symm
private lemma base_words_shCount_even : (∀ sh : Fin 3, ∃ k, shCount sh wObl = 2 * k) ∧ (∀ sh : Fin
 3, ∃ k, shCount sh wX = 2 * k) ∧ (∀ sh : Fin 3, ∃ k, shCount sh wWing = 2 * k) ∧ (∀ sh : Fin 3, ∃
 k, shCount sh wPlus = 2 * k) :=
 have f w (h : ∀ s, shCount s w = 2 * (shCount s w / 2)) s : ∃ k, shCount s w = 2 * k := ⟨_, h s⟩
 ⟨f wObl fun s => by fin_cases s <;> rfl, f wX fun s => by fin_cases s <;> rfl,
  f wWing fun s => by fin_cases s <;> rfl, f wPlus fun s => by fin_cases s <;> rfl⟩
private lemma rubik_oblNeg_raw_p {n : ℕ} (hn : 2 ≤ n) (p : Fin (n / 2) × Fin (n / 2)) (_ : 1 ≤
 p.1.1) (_ : p.1.1 < p.2.1) (u : List (Fin 36)) (ρ : Fin 24) (bO : List (Fin 36)) (hbp :
 let g : RubikGroup n := ⟨realizeWord n (mkShMap hn p.1 p.2) bO, realizeWord_mem_rubik n _ _⟩
 (∀ v o, g.1
 (corEmb hn v o) = corEmb hn v o) ∧ (∀ hodd v b, g.1 (midEmb hn hodd v b) = midEmb hn hodd v b) ∧
 (∀ (r' : Fin (n / 2)) (hr' : 1 ≤ r'.1), symOrbHom hn 1 (by rintro ⟨⟩) r' r' hr' (by rintro ⟨⟩) g =
 1 ∧ symOrbHom hn 2 (by rintro ⟨⟩) r' r' hr' (by rintro ⟨⟩) g = 1 ∧ ∀ hodd, symOrbHom hn 3 (fun _
 => hodd) r' r' hr' (by rintro ⟨⟩) g = 1) ∧ (∀ (r' s' : Fin (n / 2)) (hr' : 1 ≤ r'.1) (hrs' : r'.1
 < s'.1), ((r', s') ≠ p → symOrbHom hn 0 (by rintro ⟨⟩) r' s' hr' (fun _ => hrs') g = 1) ∧
 oblNegHom hn r' s' hr' hrs' g = 1)) (gr : RubikGroup n) (hgr : gr.1 = cubeRot n ρ * realizeWord n
 (mkShMap hn p.1 p.2) (symConjW u bO) * (cubeRot n ρ)⁻¹) : ((∀ v o, gr.1 (corEmb hn v o) = corEmb
 hn v o) ∧ (∀ hodd v b, gr.1 (midEmb hn hodd v b) = midEmb hn hodd v b)) ∧ (∀ (r' : Fin (n / 2))
 (hr' : 1 ≤ r'.1), symOrbHom hn 1 (by rintro ⟨⟩) r' r' hr' (by rintro ⟨⟩) gr = 1 ∧ symOrbHom hn 2
 (by rintro ⟨⟩) r' r' hr' (by rintro ⟨⟩) gr = 1 ∧ ∀ hodd, symOrbHom hn 3 (fun _ => hodd) r' r' hr'
 (by rintro ⟨⟩) gr = 1) ∧ (∀ (r' s' : Fin (n / 2)) (hr' : 1 ≤ r'.1) (hrs' : r'.1 < s'.1), ((r', s')
 ≠ p → symOrbHom hn 0 (by rintro ⟨⟩) r' s' hr' (fun _ => hrs') gr = 1) ∧ oblNegHom hn r' s' hr'
 hrs' gr = 1) :=
 let ⟨pc, pm, p1, po⟩ := hbp
 let fc {t o r s a b} := c3_fx hn _ (c3_r1 hn t o r s a b) hgr
 ⟨⟨c3_cr hn hgr pc, fun h => c3_md hn h hgr (pm h)⟩, fun r hr => ⟨fc (p1 r hr).1,
  fc (p1 r hr).2.1, fun h => fc ((p1 r hr).2.2 h)⟩, fun r s hr hs => ⟨fun h =>
  fc ((po r s hr hs).1 h),
   c3_fx hn _ (fun t x hx => by
    have hc : ((List.finRange 24).all fun u => (List.finRange 24).any fun v => (List.finRange
     3).all fun a => (so3Perm u a == so3Perm v a) && (xor (a == 2) (xor (so3Sign u a) (so3Perm
     u a == 2)) == so3Sign v a)) = true := rfl
    simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange, true_implies,
     Bool.and_eq_true, beq_iff_eq] at hc; rcases hc t with ⟨t', _, he⟩
    refine (congrArg (symOrbHom hn 0 _ r s hr _) (Subtype.ext ?_)).trans
     (c3_r1 hn 0 (by simp) r s hr (fun _ => hs) t' ⟨_, rhoZ_norm_rubik hn x.2⟩ hx)
    suffices e : rhoZ n * cubeRot n t * (rhoZ n)⁻¹ = cubeRot n t' by
     dsimp only; rw [← e]; group
    have rz (f : _) b : rhoZPt f b = if b == 2 then -f b else f b := by fin_cases b <;> rfl
    ext st a; rcases he a with ⟨ep, es⟩
    change rhoZPt (so3Pt t (rhoZPt st.1)) a = so3Pt t' st.1 a; simp only [rz, so3Pt, ep, ← es]
    cases a == 2 <;> cases so3Sign t a <;> cases so3Perm t' a == 2 <;> simp) hgr
    (po r s hr hs).2⟩⟩
private lemma rubik_step_oblNeg {n : ℕ} (hn : 2 ≤ n) :
 let d := n / 2
 let A24 : ℕ := Nat.factorial 24 / 2
 let bL : ℝ := (12 + 4 * Real.log ((Nat.factorial 24 : ℕ) : ℝ)) * 276
 let Pbase (g : RubikGroup n) : Prop := (parVec hn g = fun _ => false) ∧ (∀ u o, g.1 (corEmb hn u
 o) = corEmb hn u o) ∧ (∀ hodd u b, g.1 (midEmb hn hodd u b) = midEmb hn hodd u b)
 let oblFin : Finset (Fin d × Fin d) := Finset.univ.filter fun p => 1 ≤ p.1.1 ∧ p.1.1 < p.2.1
 ∀ (T : Finset (Fin d × Fin d)), T ⊆ oblFin → ∀ (K : Subgroup (Equiv.Perm (Sticker n))), K ≤
 RubikGroup n → (∀ g ∈ RubikGroup n, ∀ k ∈ K, g⁻¹ * k * g ∈ K) → (∀ x, x ∈ K ↔ ∃ hx : x ∈
 RubikGroup n, Pbase ⟨x, hx⟩ ∧ (∀ (r : Fin d) (hr : 1 ≤ r.1), symOrbHom hn 1 (by rintro ⟨⟩) r r hr
 (by rintro ⟨⟩) ⟨x, hx⟩ = 1 ∧ symOrbHom hn 2 (by rintro ⟨⟩) r r hr (by rintro ⟨⟩) ⟨x, hx⟩ = 1 ∧ ∀
 hodd, symOrbHom hn 3 (fun _ => hodd) r r hr (by rintro ⟨⟩) ⟨x, hx⟩ = 1) ∧ (∀ (r s : Fin d) (hr : 1
 ≤ r.1) (hrs : r.1 < s.1), symOrbHom hn 0 (by rintro ⟨⟩) r s hr (fun _ => hrs) ⟨x, hx⟩ = 1 ∧ ((r,
 s) ∉ T → oblNegHom hn r s hr hrs ⟨x, hx⟩ = 1))) → ChainProp n K (A24 ^ T.card) ((T.card : ℝ) * bL)
 := by
 classical
 intro d A24 bL Pbase oblFin T; obtain ⟨bO, hO⟩ : ∃ x, wObl=x := ⟨_, rfl⟩
 have hbO := (base_words_pure_op hn bO wX wWing wPlus wMidf wMid3 hO rfl rfl rfl rfl rfl).1
 have cm : (((List.finRange 8).all fun a => (List.finRange 3).all fun b =>
  let p := rhoZSym (corSymPt a b)
  p == corSymPt (corFind p).1 (corFind p).2) && ((List.finRange 12).all fun a =>
  [false, true].all fun b => let p := rhoZSym (midSymPt a b)
  p == midSymPt (midFind p).1 (midFind p).2))=true := rfl
 simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at cm
 refine Finset.induction_on T (fun _ K _ _ hK => ?_) (fun p T np ih sub K2 h2G h2N hK2 => ?_)
 · obtain rfl : K = ⊥ := Subgroup.ext fun x => ⟨fun m => by
    rcases (hK x).mp m with ⟨hx, ⟨_, c, d⟩, h1, h0⟩; have f := (corFix_of_one hn _).mpr c
    exact congrArg (·.1) (rubik_eq_one_of_orbits hn ⟨x, hx⟩ f.1 f.2 (fun h => (c3_m1 hn h
     _).mpr (d h)) (fun r u => (h1 r u).1) (fun r u => (h1 r u).2.1)
     (fun h r u => (h1 r u).2.2 h)
     (fun r s a b => (h0 r s a b).1) fun r s a b => (h0 r s a b).2 (by simp)),
    fun h => h.symm ▸ one_mem K⟩
   refine ⟨bot_le, by simp, by simp, by simp, by simp, fun Gf hG Kf hKf f => ?_⟩
   obtain rfl : Kf={1} := Finset.ext fun x => (hKf x).trans Finset.mem_singleton.symm
   exact ⟨fun hf => by
    rw [Finset.sum_eq_zero fun g h => by
     have := hf g ((hG g).mp h); simp only [Finset.sum_singleton, mul_one] at this; simp [this]]
    exact mul_nonneg (by norm_num) (qtmUnnormDir_nonneg n Gf f),
    by simp [cosetEnt]⟩
 · rcases (Finset.mem_filter.mp (sub (Finset.mem_insert_self p T))).2 with ⟨hr, hs⟩
   have h1 := ih ((Finset.subset_insert p T).trans sub)
    (c3_kr K2 h2G (oblNegHom hn p.1 p.2 hr hs)) (fun _ h => h2G h.1) (c3_kn h2G h2N _)
    fun x => by
     change (∃ m : x ∈ K2, _) ↔ _; simp only [hK2, Finset.mem_insert, not_or]
     exact ⟨fun ⟨⟨g, a, b, c⟩, e⟩ => ⟨g, a, b, fun r s u v => ⟨(c r s u v).1, fun h =>
      if q : (r, s)=p then by rcases p with ⟨_, _⟩; cases q; exact e
      else (c r s u v).2 ⟨q, h⟩⟩⟩, fun ⟨g, a, b, c⟩ => ⟨⟨g, a, b, fun r s u v =>
       ⟨(c r s u v).1, fun h => (c r s u v).2 h.2⟩⟩, (c p.1 p.2 hr hs).2 np⟩⟩
   rw [Finset.card_insert_of_notMem np, pow_succ, Nat.cast_add, Nat.cast_one, add_one_mul]
   refine rubik_h24_step hn 0 (by simp) p.1 p.2 hr (fun _ => hs) (by simp) true (fun _ => rfl)
    h1 (fun _ h => h.1) h2G h2N (fun x m => ((hK2 x).mp m).2.1.1)
    (fun _ m => ⟨(⟨m, ·⟩), (·.2)⟩) fun u t => ?_
   simp only [ite_true]
   have rm := cubeRot_norm_rubik hn t (realizeWord_mem_rubik n (mkShMap hn p.1 p.2)
    (symConjW u wObl)); set w0 := cubeRot n t*realizeWord n _ _*(cubeRot n t)⁻¹
   have hp := rubik_oblNeg_raw_p hn p hr hs u t bO (hbO p.1 p.2 hr hs) ⟨w0, rm⟩ (hO ▸ rfl)
   let s0 : Fin 3 → Fin d := fun _ => ⟨0, by omega⟩
   have hc v o : (rhoZ n*w0*(rhoZ n)⁻¹) (corEmb hn v o)=corEmb hn v o :=
    let oi : Fin 3 := ⟨o.val, o.val_lt⟩; let q := corFind (rhoZSym (corSymPt v oi))
    c3_cx _ _ (Subtype.ext ((c3_ze s0 _).trans ((congrArg (embSymPt n s0)
     (cm.1 v oi)).trans (congrArg (embSymPt n s0 <| corSymPt q.1 ·)
      (Fin.ext (ZMod.val_natCast_of_lt q.2.2).symm))))) (hp.1.1 q.1 q.2.1)
   let rS := c3_zs hn rm; have h3 r (r1 : 1 ≤ r.1) : _ ∧ _ ∧ _ := ⟨rS 1 (by simp) (by simp) r r1
    (hp.2.1 r r1).1, rS 2 (by simp) (by simp) r r1 (hp.2.1 r r1).2.1,
    fun h => rS 3 (fun _ => h) (by simp) r r1 ((hp.2.1 r r1).2.2 h)⟩
   exact (hK2 _).mpr ⟨rhoZ_norm_rubik hn rm, ⟨c3_p0 hn _ hc fun r r1 => (h3 r r1).1, hc,
    fun ho v b => let q := midFind (rhoZSym (midSymPt v b))
     c3_cx _ _ (Subtype.ext ((c3_ze s0 _).trans
      (congrArg (embSymPt n s0) (cm.2 v b (by cases b <;> simp))))) (hp.1.2 ho q.1 q.2)⟩, h3,
    fun r s r1 rs => ⟨(hp.2.2 r s r1 rs).2, fun h => (congrArg (symOrbHom hn 0 _ r s r1 _)
     (Subtype.ext (c3_z2 n _))).trans ((hp.2.2 r s r1 rs).1 fun e => h (e ▸
     Finset.mem_insert_self p T))⟩⟩
private lemma parVec_rot_conj_even {n : ℕ} (hn : 2 ≤ n) (sh : Fin 3 → Fin (n / 2)) (u bw : List (Fin
 36)) (ρ : Fin 24) (hev : ∀ a : Fin 3, ∃ k, shCount a bw = 2 * k) (gr : RubikGroup n) (hgr : gr.1 =
 cubeRot n ρ * realizeWord n sh (symConjW u bw) * (cubeRot n ρ)⁻¹) : parVec hn gr = fun _ => false
 :=
 parVec_rot_symConjW hn sh ρ u bw (fun a => let ⟨k, h⟩ := hev a; ⟨k, by omega⟩) gr hgr
private lemma rubik_x_word_mem {n : ℕ} (hn : 2 ≤ n) (r : Fin (n / 2)) (u : List (Fin 36)) (ρ : Fin
 24) (bw : List (Fin 36)) (hev : ∀ sh : Fin 3, ∃ k, shCount sh bw = 2 * k) (hbp :
 let gx : RubikGroup n := ⟨realizeWord n (mkShMap hn r r) bw, realizeWord_mem_rubik n _ _⟩
 (∀ v o, gx.1 (corEmb hn v o) = corEmb hn v o) ∧ (∀ hodd v b, gx.1 (midEmb hn hodd v b) = midEmb hn
 hodd v b) ∧ (∀ (r' : Fin (n / 2)) (hr' : 1 ≤ r'.1), symOrbHom hn 1 (by rintro ⟨⟩) r' r' hr' (by
 rintro ⟨⟩) gx = 1 ∧ (r' ≠ r → symOrbHom hn 2 (by rintro ⟨⟩) r' r' hr' (by rintro ⟨⟩) gx = 1) ∧ ∀
 hodd, symOrbHom hn 3 (fun _ => hodd) r' r' hr' (by rintro ⟨⟩) gx = 1)) (gr : RubikGroup n) (hgr :
 gr.1 = cubeRot n ρ * realizeWord n (mkShMap hn r r) (symConjW u bw) * (cubeRot n ρ)⁻¹) : ((parVec
 hn gr = fun _ => false) ∧ (∀ v o, gr.1 (corEmb hn v o) = corEmb hn v o) ∧ (∀ hodd v b, gr.1
 (midEmb hn hodd v b) = midEmb hn hodd v b)) ∧ (∀ (r' : Fin (n / 2)) (hr' : 1 ≤ r'.1), symOrbHom hn
 1 (by rintro ⟨⟩) r' r' hr' (by rintro ⟨⟩) gr = 1 ∧ (r' ≠ r → symOrbHom hn 2 (by rintro ⟨⟩) r' r'
 hr' (by rintro ⟨⟩) gr = 1) ∧ ∀ hodd, symOrbHom hn 3 (fun _ => hodd) r' r' hr' (by rintro ⟨⟩) gr =
 1) :=
 let ⟨pc, pm, p1⟩ := hbp
 let fc {t o s a b} := c3_fx hn _ (c3_r1 hn t o s s a b) hgr
 ⟨⟨parVec_rot_conj_even hn _ u bw ρ hev gr hgr, c3_cr hn hgr pc, fun h => c3_md hn h
  hgr (pm h)⟩, fun s hs => ⟨fc (p1 s hs).1, fun h => fc ((p1 s hs).2.1 h),
  fun h => fc ((p1 s hs).2.2 h)⟩⟩
private lemma rubik_wing_word_mem {n : ℕ} (hn : 2 ≤ n) (r : Fin (n / 2)) (u : List (Fin 36)) (ρ :
 Fin 24) (bw : List (Fin 36)) (hev : ∀ sh : Fin 3, ∃ k, shCount sh bw = 2 * k) (hbp :
 let gw : RubikGroup n := ⟨realizeWord n (mkShMap hn r r) bw, realizeWord_mem_rubik n _ _⟩
 (∀ v o, gw.1 (corEmb hn v o) = corEmb hn v o) ∧ (∀ hodd v b, gw.1 (midEmb hn hodd v b) = midEmb hn
 hodd v b) ∧ (∀ (r' : Fin (n / 2)) (hr' : 1 ≤ r'.1), (r' ≠ r → symOrbHom hn 1 (by rintro ⟨⟩) r' r'
 hr' (by rintro ⟨⟩) gw = 1) ∧ ∀ hodd, symOrbHom hn 3 (fun _ => hodd) r' r' hr' (by rintro ⟨⟩) gw =
 1)) (gr : RubikGroup n) (hgr : gr.1 = cubeRot n ρ * realizeWord n (mkShMap hn r r) (symConjW u bw)
 * (cubeRot n ρ)⁻¹) : ((parVec hn gr = fun _ => false) ∧ (∀ v o, gr.1 (corEmb hn v o) = corEmb hn v
 o) ∧ (∀ hodd v b, gr.1 (midEmb hn hodd v b) = midEmb hn hodd v b)) ∧ (∀ (r' : Fin (n / 2)) (hr' :
 1 ≤ r'.1), (r' ≠ r → symOrbHom hn 1 (by rintro ⟨⟩) r' r' hr' (by rintro ⟨⟩) gr = 1) ∧ ∀ hodd,
 symOrbHom hn 3 (fun _ => hodd) r' r' hr' (by rintro ⟨⟩) gr = 1) :=
 let ⟨pc, pm, p1⟩ := hbp
 let fc {t o s a b} := c3_fx hn _ (c3_r1 hn t o s s a b) hgr
 ⟨⟨parVec_rot_conj_even hn _ u bw ρ hev gr hgr, c3_cr hn hgr pc, fun h => c3_md hn h
  hgr (pm h)⟩, fun s hs => ⟨fun h => fc ((p1 s hs).1 h), fun h => fc ((p1 s hs).2 h)⟩⟩
private lemma rubik_plus_word_mem {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (r : Fin (n / 2)) (u : List
 (Fin 36)) (ρ : Fin 24) (bw : List (Fin 36)) (hev : ∀ sh : Fin 3, ∃ k, shCount sh bw = 2 * k) (hbp
 : let gp : RubikGroup n := ⟨realizeWord n (mkShMap hn r r) bw, realizeWord_mem_rubik n _ _⟩
 (∀ v o, gp.1 (corEmb hn v o) = corEmb hn v o) ∧ (∀ v b, gp.1 (midEmb hn hodd v b) = midEmb hn hodd
 v b) ∧ (∀ (r' : Fin (n / 2)) (hr' : 1 ≤ r'.1), r' ≠ r → symOrbHom hn 3 (fun _ => hodd) r' r' hr'
 (by rintro ⟨⟩) gp = 1)) (gr : RubikGroup n) (hgr : gr.1 = cubeRot n ρ * realizeWord n (mkShMap hn
 r r) (symConjW u bw) * (cubeRot n ρ)⁻¹) : ((parVec hn gr = fun _ => false) ∧ (∀ v o, gr.1 (corEmb
 hn v o) = corEmb hn v o) ∧ (∀ h v b, gr.1 (midEmb hn h v b) = midEmb hn h v b)) ∧ (∀ (r' : Fin (n
 / 2)) (hr' : 1 ≤ r'.1), r' ≠ r → symOrbHom hn 3 (fun _ => hodd) r' r' hr' (by rintro ⟨⟩) gr = 1)
 :=
 let ⟨pc, pm, p3⟩ := hbp
 ⟨⟨parVec_rot_conj_even hn _ u bw ρ hev gr hgr, c3_cr hn hgr pc, fun _ => c3_md hn hodd
  hgr pm⟩, fun s hs h => c3_fx hn _ (c3_r1 hn 3 _ s s hs _) hgr (p3 s hs h)⟩
private lemma rubik_ltop_bound {n : ℕ} (hn : 2 ≤ n) :
 let d := n / 2
 let E := if n % 2 = 0 then (d - 1) ^ 2 else d * (d - 1)
 let Kcnt := if n % 2 = 0 then E + (d - 1) else E + (d - 1) + 2
 let bL : ℝ := (12 + 4 * Real.log ((Nat.factorial 24 : ℕ) : ℝ)) * 276
 (((Kcnt + 2 : ℕ) : ℝ) * bL + (12 + 4 * Real.log ((2 ^ d : ℕ) : ℝ)) * (1 / 24)) ≤ 438000 * (d : ℝ)
 ^ 2 := by
 intro d E Kcnt bL
 have h4 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1 / 4 : ℝ)) 16
 rw [← Real.exp_nat_mul] at h4; norm_num at h4
 have e4 := pow_le_pow_left₀ (by norm_num) (by linarith : (24 : ℝ) ≤ Real.exp 4) 24
 rw [← Real.exp_nat_mul, show (24 : ℕ)*(4 : ℝ)=96 by norm_num] at e4
 have hl := (Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos 24))
  ((show (Nat.factorial 24 : ℝ) ≤ 24 ^ 24 by exact_mod_cast Nat.factorial_le_pow 24).trans
   e4)).trans (Real.log_exp 96).le
 have hk : ((Kcnt+2 : ℕ) : ℝ) ≤ 4*(d : ℝ) ^ 2 := by
  have : Kcnt+2 ≤ 4*(d*d) := by
   dsimp only [Kcnt, E]; set k := d - 1; have : d=k+1 := by omega
   split_ifs <;> nlinarith
  simpa [sq] using (Nat.cast_le (α := ℝ)).mpr this
 have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
 have := mul_le_mul hk (show bL ≤ 109296 by dsimp only [bL]; linarith) (by
  dsimp only [bL]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr (Nat.factorial_pos 24))])
  (by positivity)
 have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
 rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; nlinarith
private lemma rubik_oblFin_card (d : ℕ) (hd1 : 1 ≤ d) : 2 * ((Finset.univ : Finset (Fin d × Fin
 d)).filter fun p => 1 ≤ p.1.1 ∧ p.1.1 < p.2.1).card = (d - 1) * (d - 2) := by
 let F : Finset (Fin d × Fin d):=Finset.univ.filter fun p => 1 ≤ p.1.1 ∧ p.1.1 < p.2.1
 have : ((Finset.univ.erase (⟨0,hd1⟩ : Fin d)).offDiag).card =
  (F ∪ F.image Prod.swap).card:=congrArg _ <| Finset.ext fun ⟨r,s⟩ => by
  simp only [F,Finset.mem_offDiag,Finset.mem_erase,Finset.mem_union,Finset.mem_filter,
   Finset.mem_image,Finset.mem_univ,true_and,and_true,ne_eq,Fin.ext_iff,Prod.exists]
  exact ⟨fun ⟨_,_,c⟩ => (lt_or_gt_of_ne c).imp (⟨by omega, ·⟩) fun h =>
   ⟨s,r,⟨by omega,h⟩,rfl⟩,by
   rintro (⟨_,_⟩ | ⟨a,b,⟨_,_⟩,e⟩); · omega
   rcases Prod.mk.inj e with ⟨rfl,rfl⟩;dsimp only [Prod.swap] at *; omega⟩
 rw [Finset.offDiag_card,Finset.card_erase_of_mem (by simp),Finset.card_fin,
  Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ a b => by
   rcases Finset.mem_image.mp b with ⟨p,bp,rfl⟩
   exact lt_asymm (Finset.mem_filter.mp a).2.2 (Finset.mem_filter.mp bp).2.2),
  Finset.card_image_of_injective _ Prod.swap_injective, ← two_mul] at this
 rw [← Nat.mul_sub_one] at this;exact this.symm
private lemma cor_mid_words_shCount_even : (∀ sh : Fin 3, Even (shCount sh wMidf)) ∧ (∀ sh : Fin 3,
 Even (shCount sh wMid3)) ∧ (∀ sh : Fin 3, Even (shCount sh wCort)) ∧ (∀ sh : Fin 3, Even (shCount
 sh wCor3)) :=
 have f w (h : ∀ s, shCount s w = shCount s w / 2 + shCount s w / 2) s : Even _ := ⟨_, h s⟩
 ⟨f wMidf fun s => by fin_cases s <;> rfl, f wMid3 fun s => by fin_cases s <;> rfl,
  f wCort fun s => by fin_cases s <;> rfl, f wCor3 fun s => by fin_cases s <;> rfl⟩
private lemma rubik_kcent_card {n : ℕ} (hn : 2 ≤ n) (hKP : Nat.card {x : Equiv.Perm (Sticker n) | ∃
 hx : x ∈ RubikGroup n, (parVec hn ⟨x, hx⟩ = fun _ => false) ∧ (∀ u o, x (corEmb hn u o) = corEmb hn
 u o) ∧ (∀ hodd u b, x (midEmb hn hodd u b) = midEmb hn hodd u b)} = (Nat.factorial 24 / 2) ^ ((if
 Even n then (n / 2 - 1) ^ 2 else (n / 2) * (n / 2 - 1)) + (n / 2 - 1))) : Nat.card {g : RubikGroup
 n // (∀ u o, g.1 (corEmb hn u o) = corEmb hn u o) ∧ (∀ hodd u b, g.1 (midEmb hn hodd u b) = midEmb
 hn hodd u b) ∧ ∀ (r : Fin (n / 2)) (hr : 1 ≤ r.1), symOrbHom hn 1 (by rintro ⟨⟩) r r hr
 (by rintro ⟨⟩) g = 1} = (Nat.factorial 24 / 2) ^ (if Even n then (n / 2 - 1) ^ 2
 else (n / 2) * (n / 2 - 1))
 := by
 classical
 let C : Finset (Fin (n / 2)):=Finset.univ.erase ⟨0,by omega⟩
 have B (r : C) : 1 ≤ r.1.1:=Nat.pos_of_ne_zero fun e =>
  (Finset.mem_erase.mp r.2).1 (Fin.ext e)
 obtain ⟨bW,hW⟩ : ∃ x,wWing=x:=⟨_,rfl⟩
 have pw:=(base_words_pure_op hn wObl wX bW wPlus wMidf wMid3 rfl rfl hW rfl rfl rfl).2.2.1
 let KP : Subgroup (Equiv.Perm (Sticker n)) :=
  {carrier:={x | ∃ hx,(parVec hn ⟨x,hx⟩=fun _ => false) ∧ (∀ u o,x (corEmb hn u o) =
    corEmb hn u o) ∧ ∀ h u b,x (midEmb hn h u b)=midEmb hn h u b}
   one_mem' := ⟨one_mem _,parVec_one hn,fun _ _ => rfl,fun _ _ _ => rfl⟩
   mul_mem' := fun ⟨a,p1,c1,m1⟩ ⟨b,p2,c2,m2⟩ => ⟨mul_mem a b,funext fun r => by
    simpa [p1,p2] using parVec_mul hn ⟨_,a⟩ ⟨_,b⟩ r,
    fun _ _ => by simp [c2,c1],fun h _ _ => by simp [m2 h,m1 h]⟩
   inv_mem' := fun ⟨a,p,c,m⟩ => ⟨inv_mem a,(c3_pi hn ⟨_,a⟩).trans p,
    fun u o => Equiv.Perm.inv_eq_iff_eq.mpr (c u o).symm,
    fun h u b => Equiv.Perm.inv_eq_iff_eq.mpr (m h u b).symm⟩}
 let A:=alternatingGroup (Fin 24)
 let F : KP →* C → A :=
  {toFun:=fun x r => ⟨symOrbHom hn 1 (by simp) r.1 r.1 (B r) (by simp) ⟨x.1,x.2.1⟩,
    ((all_orbits_even_of_parVec hn _ x.2.2.1).2.2.1 r.1 (B r)).1⟩
   map_one' := funext fun _ => Subtype.ext (map_one _)
   map_mul' := fun a b => funext fun _ =>
    Subtype.ext ((symOrbHom ..).map_mul ⟨a.1,a.2.1⟩ ⟨b.1,b.2.1⟩)}
 have hs : Function.Surjective F:=fun w => by
  let f (x : List C) s:=if s ∈ x then w s else 1
  suffices ∀ l,f l ∈ F.range by simpa [f] using this Finset.univ.toList
  intro l;induction l with
  | nil => exact ⟨1,by ext s;simp [f]⟩
  | cons r l ih =>
   by_cases m : r ∈ l
   · rwa [show f (r :: l)=f l from funext fun s => by by_cases h : s=r <;> simp [f,h,m]]
   · let D : A →* C → A :=
      {toFun:=fun t s => if s=r then t else 1,map_one' := by ext;split_ifs <;> rfl
       map_mul' := fun _ _ => funext fun s => by by_cases h : s=r <;> simp [h]}
     rw [show f (r :: l)=D (w r)*f l from funext fun s => by
      by_cases h : s=r <;> simp [f,D,h,m]]
     refine mul_mem (c3_al (F.range.comap D) (fun a b c ab bc ac => by
     rcases cubeRot_symOrbEmb hn 1 (by simp) r.1 r.1 (B r) (by simp) a with
      ⟨p,ha,hp⟩
     have ne {y} (h : a ≠ y) : p⁻¹ y ≠ 0:=fun e => h (by rw [← ha, ← e];simp)
     rcases c3_s3 1 c3_ow.2 (ne ab) (ne ac) (p.symm.injective.ne bc.symm) with
      ⟨hd,_,_,ev⟩
     let u:=wingS1 (p⁻¹ b);let gm:=cubeRot_norm_rubik hn a (realizeWord_mem_rubik n
      (mkShMap hn r.1 r.1) (symConjW (u ++ wingS2 (symOrbEval 1 (symInvW u) (p⁻¹ c))) wWing))
     have wm:=rubik_wing_word_mem hn r.1 _ a bW (hW ▸ base_words_shCount_even.2.2.1)
      (pw r.1 (B r)) ⟨_,gm⟩ (by dsimp only;rw [hW])
     refine ⟨⟨_,gm,wm.1⟩,funext fun s => Subtype.ext ?_⟩
     by_cases e : s=r
     · subst e;simp only [F,D,MonoidHom.coe_mk,OneHom.coe_mk,ite_true]
       exact (c3_sa hn 1 _ s.1 s.1 (B s) _ hd ev hp).trans (by rw [ha];simp)
     · exact ((wm.2 s.1 (B s)).1 (e <| Subtype.ext ·)).trans (by simp [D,e])) (w r)) ih
 have hm:=(Subgroup.card_eq_card_quotient_mul_card_subgroup F.ker).trans
  (congrArg (· * _) (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective F hs).toEquiv))
 rw [show Nat.card KP=_ from hKP,pow_add,show Nat.card (C → A) =
  (Nat.factorial 24 / 2) ^ (n / 2 - 1) by
   simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe,A,C,
    card_alt_fin (by omega : 2 ≤ 24),Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_fin],mul_comm] at hm
 exact (Nat.card_congr
  {toFun:=fun ⟨g,c,m,w⟩ => (⟨⟨g.1,g.2,c3_p0 hn g c w,c,m⟩,
    funext fun r => Subtype.ext (w r.1 (B r))⟩ : F.ker)
   invFun:=fun ⟨k,h⟩ => ⟨⟨k.1,k.2.choose⟩,k.2.choose_spec.2.1,k.2.choose_spec.2.2,
    fun r u => congrArg (fun f =>
    (f ⟨r,Finset.mem_erase.mpr ⟨fun e => by simp [e] at u,Finset.mem_univ _⟩⟩).1) h⟩
   left_inv:=fun ⟨⟨_,_⟩,_,_,_⟩ => rfl,right_inv:=fun ⟨⟨_,_⟩,_⟩ => rfl}).trans
  (Nat.eq_of_mul_eq_mul_left
   (Nat.pow_pos (Nat.div_pos (show 2 ≤ _ from Nat.factorial_le (by omega : 2 ≤ 24))
    (by omega))) hm.symm)
private lemma rubik_mid_steps {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (KP Kcf : Subgroup (Equiv.Perm
 (Sticker n))) (hKP : ∀ x, x ∈ KP ↔ ∃ hx : x ∈ RubikGroup n, (parVec hn ⟨x, hx⟩ = fun _ => false) ∧
 (∀ u o, x (corEmb hn u o) = corEmb hn u o) ∧ (∀ ho u b, x (midEmb hn ho u b) = midEmb hn ho u b))
 (hKcf : ∀ x, x ∈ Kcf ↔ ∃ hx : x ∈ RubikGroup n, (parVec hn ⟨x, hx⟩ = fun _ => false) ∧ (∀ u o, x
 (corEmb hn u o) = corEmb hn u o)) (hKP0 : ChainProp n KP ((Nat.factorial 24 / 2) ^ ((n / 2) * (n /
 2 - 1) + (n / 2 - 1))) (((((n / 2) * (n / 2 - 1) + (n / 2 - 1) : ℕ) : ℝ)) * ((12 + 4 * Real.log
 ((Nat.factorial 24 : ℕ) : ℝ)) * 276))) : ChainProp n Kcf (Nat.factorial 12 * 2 ^ 10 *
 (Nat.factorial 24 / 2) ^ ((n / 2) * (n / 2 - 1) + (n / 2 - 1))) (((((n / 2) * (n / 2 - 1) + (n / 2
 - 1) + 2 : ℕ) : ℝ)) * ((12 + 4 * Real.log ((Nat.factorial 24 : ℕ) : ℝ)) * 276)) := by
 classical
 let E : Fin 3 → Fin (n / 2):=fun _ => ⟨0,by omega⟩;let X:=cor_mid_words_shCount_even
 let R:=realizeWord n E;let M:=realizeWord_mem_rubik n E;let D:=cubeRot n
 let H:=midCubHom hn hodd;let B:=midFl hn hodd;let S:=midFl_spec hn hodd
 let m1:=c3_m1 hn hodd;let rN:=cubeRot_norm_rubik hn;let cE:=corEmb hn
 have cfG : Kcf ≤ RubikGroup n:=fun x h => ((hKcf x).mp h).1
 have cfN g (hg : g ∈ RubikGroup n) k (hk : k ∈ Kcf) : g⁻¹ * k*g ∈ Kcf :=
  let ⟨kG,hp,hc⟩:=(hKcf k).mp hk
  (hKcf _).mpr ⟨mul_mem (mul_mem (inv_mem hg) kG) hg,funext fun r => by
   change parVec hn (⟨g,hg⟩⁻¹ * ⟨k,kG⟩*⟨g,hg⟩) r=false
   simp [parVec_mul,c3_pi,hp],fun u o => by
   have s:=(corTw_spec hn ⟨g,hg⟩).2 u o
   change g⁻¹ (k (g _))=_;rw [s,hc, ← s];exact g.symm_apply_apply _⟩
 obtain ⟨bMf,hMf⟩ : ∃ x,wMidf=x:=⟨_,rfl⟩;obtain ⟨bM3,hM3⟩ : ∃ x,wMid3=x:=⟨_,rfl⟩
 have pm:=(base_words_pure_op hn wObl wX wWing wPlus bMf bM3 rfl rfl rfl rfl hMf hM3).2.2.2.2
 let K1:=c3_kr Kcf cfG H;have G : K1 ≤ RubikGroup n:=fun _ h => cfG h.1
 let F x:=if h : x ∈ RubikGroup n then B ⟨x,h⟩ else fun _ => false
 have fm (a b : RubikGroup n) (hb : H b=1) : B (a*b)=fun u => xor (B a u) (B b u) :=
  funext fun u => by
   have e:=(S (a*b)).2 u false;have e2:=(S b).2 u false
   simp only [show midCubHom hn hodd b=1 from hb,Equiv.Perm.coe_one,id_eq] at e2
   change a.1 (b.1 _)=_ at e;rw [e2,(S a).2] at e
   have q:=(Prod.mk.inj (midEmb_inj hn hodd e)).2;dsimp only [B];revert q
   cases midFl hn hodd (a*b) u <;> cases midFl hn hodd a u <;> cases midFl hn hodd b u <;> simp
 let Y:=cubeRot_mid_cocycle hn hodd;let P r:=(Y r).choose
 have V r:=(Y r).choose_spec.choose_spec
 have J r u : (cubeRot n r)⁻¹ (midEmb hn hodd u false) =
  midEmb hn hodd ((P r)⁻¹ u) ((Y r).choose_spec.choose ((P r)⁻¹ u)) :=
  Equiv.Perm.inv_eq_iff_eq.mpr (((V r).2 ((P r)⁻¹ u) _).trans (by
   rw [Bool.xor_self,show (Y r).choose ((P r)⁻¹ u)=u from (P r).apply_symm_apply u])).symm
 have c2 : ((List.finRange 12).all fun x => ((List.finRange 24).countP fun r =>
  (midFind (so3Sym r (midSymPt 2 false))).1 == x) == 2)=true:=rfl
 have T a : (Finset.univ.filter (P · 2=a)).card=2:=by
  simpa only [P,(V _).1,beq_iff_eq] using (list_countP_eq_card _).trans
   (beq_iff_eq.mp (List.all_eq_true.mp c2 a (List.mem_finRange _)))
 have W:=c3_mf;simp only [List.all_eq_true,List.mem_finRange,true_implies,
  Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq] at W
 let z1 j r:=D r*R (symConjW (midS1 j) wMidf)*(D r)⁻¹
 have N {w bw} (hw : w=bw) (ev : ∀ s,Even (shCount s bw)) (hc : ∀ u o,R bw (cE u o)=cE u o)
  u r : D r*R (symConjW u w)*(D r)⁻¹ ∈ Kcf:=(hKcf _).mpr ⟨rN r (M _),
  parVec_rot_symConjW hn E r u bw ev ⟨_,rN r (M (symConjW u w))⟩ (by dsimp only;rw [hw]),
  c3_cr hn (congrArg (fun x => D r*R (symConjW u x)*(D r)⁻¹) hw) hc⟩
 have Z {j} (hj : j ≠ 2) r : z1 j r ∈ K1 ∧
  ∀ k ∈ K1,F (k*z1 j r)=flipStep (P r 2) (P r j) (F k):=by
  rcases (W j).resolve_left hj with ⟨⟨dm,_⟩,ha⟩
  have rm:=rN r (M (symConjW (midS1 j) wMidf))
  have he u : H ⟨z1 j r,rm⟩ u=u ∧ B ⟨z1 j r,rm⟩ u=(u == P r 2 || u == P r j):=by
   have h:=(S ⟨z1 j r,rm⟩).2 u false;set v:=(P r)⁻¹ u
   have hw:=midEmb_word hn hodd _ (fun c m => Nat.lt_succ_of_le (dm c m)) v
   dsimp only [z1,D,R,Equiv.Perm.mul_apply] at h
   rw [J r u,(S ⟨_,M _⟩).2,hw.1.trans (ha v).1,hw.2.trans (ha v).2,(V r).2,
    show (Y r).choose v=u from (P r).apply_symm_apply u] at h
   refine (Prod.mk.inj (midEmb_inj hn hodd h.symm)).imp id fun e => ?_
   have q x : (v == x)=(u == P r x):=Bool.eq_iff_iff.mpr (beq_iff_eq.trans
    (Equiv.Perm.inv_eq_iff_eq.trans beq_iff_eq.symm))
   dsimp only [B];rw [q 2,q j] at e;dsimp only [v] at e;revert e
   cases midFl hn hodd ⟨z1 j r,rm⟩ u <;> cases (Y r).choose_spec.choose ((P r)⁻¹ u) <;>
    cases u == P r 2 || u == P r j <;> simp
  refine ⟨⟨N hMf (hMf ▸ X.1) (fun x y => (pm x y).1) _ r,Equiv.ext fun u => (he u).1⟩,
   fun k hk => (dif_pos (mul_mem (G hk) rm)).trans ((fm ⟨k,G hk⟩ ⟨_,rm⟩
    (Equiv.ext fun x => (he x).1)).trans (funext fun u => ?_))⟩
  dsimp only [F,flipStep];rw [dif_pos (G hk),(he u).2]
  by_cases a : u=P r 2 <;> by_cases b : u=P r j <;> cases B ⟨k,G hk⟩ u <;>
   simp [a,b,(P r).injective.ne hj]
 let Q:=flipSub 12;have f1 x (m : x ∈ K1) : F x ∈ Q:=Finset.mem_filter.mpr
  ⟨by simp,by rw [show F x=_ from dif_pos (G m)];exact (S _).1⟩
 have sF q (h : q ∈ Q) : ∃ x ∈ K1,F x=q:=by
  rcases (Finset.mem_filter.mp h).2 with ⟨t,e⟩;clear h;revert q
  induction t with
  | zero =>
   intro q h;refine ⟨1,one_mem _,(dif_pos (one_mem _)).trans (((m1 1).mpr
    fun _ _ => rfl).2.trans (funext fun i => (Bool.eq_false_iff.mpr fun e => ?_).symm))⟩
   exact (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨by simp,e⟩⟩).ne' h
  | succ t ih =>
   intro q h;rcases Finset.one_lt_card.mp (lt_of_lt_of_eq (by omega) h.symm) with ⟨a,ha,b,hb,d⟩
   have d' := d.symm;rcases ih (flipStep a b q) (by
    rw [show Finset.univ.filter (flipStep a b q · = true) =
     ((Finset.univ.filter (q · = true)).erase a).erase b from Finset.ext fun u => by
      by_cases c : u=a <;> by_cases f : u=b <;>
       simp [flipStep,c,f,d', (Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2],
     Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨d', hb⟩),Finset.card_erase_of_mem ha,h]
    omega) with ⟨x,hx,xe⟩
   rcases Finset.card_pos.mp (lt_of_lt_of_eq zero_lt_two (T a).symm) with ⟨r,hr⟩
   have ea:=(Finset.mem_filter.mp hr).2
   have hj : (P r)⁻¹ b ≠ 2:=fun e => d (by rw [← ea, ← e];simp)
   refine ⟨_,mul_mem hx (Z hj r).1,((Z hj r).2 x hx).trans (funext fun u => ?_)⟩
   rw [xe,ea,show P r ((P r)⁻¹ b)=b from (P r).apply_symm_apply b]
   by_cases c : u=a <;> by_cases f : u=b <;> simp [flipStep,c,f,d']
 have kF a (ha : a ∈ K1) b (hb : b ∈ K1) : F a=F b ↔ a⁻¹ * b ∈ KP:=by
  have c:=mul_mem (inv_mem ha) hb
  have m u : B ⟨b,G hb⟩ u =
   xor (B ⟨a,G ha⟩ u) (B ⟨_,G c⟩ u):=(congrArg (B · u)
    (Subtype.ext (mul_inv_cancel_left a b).symm)).trans (congrFun (fm ⟨a,G ha⟩ ⟨_,G c⟩ c.2) u)
  dsimp only [F];rw [dif_pos (G ha),dif_pos (G hb),hKP]
  refine ⟨fun e => let ⟨_,p,g⟩:=(hKcf _).mp c.1;⟨G c,p,g,fun ho =>
   Subsingleton.elim hodd ho ▸ (m1 ⟨_,G c⟩).mp ⟨c.2,funext fun u => by
    have q:=m u;rw [e] at q;dsimp only [B] at q;revert q
    cases midFl hn hodd ⟨b,G hb⟩ u <;> cases midFl hn hodd ⟨_,G c⟩ u <;> simp⟩⟩,
   fun ⟨_,_,_,d⟩ => funext fun u => ((m u).trans (by
    rw [show B _ u=_ from congrFun ((m1 ⟨_,G c⟩).mpr (d hodd)).2 u,Bool.xor_false])).symm⟩
 have hP1 : KP ≤ K1:=fun x m => let ⟨g,p,c,d⟩:=(hKP x).mp m
  ⟨(hKcf x).mpr ⟨g,p,c⟩,((m1 _).mpr (d hodd)).1⟩
 have cF : Q.card=2 ^ 11:=flipSub_card (by omega)
 have hC1:=chain_extend hKP0 hP1 G (c3_kn cfG cfN _) Q
  (by rw [cF];omega) F f1 sF kF (by norm_num : (0 : ℝ) ≤ 242) (by norm_num)
  fun Gf F2 hGf hF2 f hi hz => by
   let I : Finset (Fin 12 × Fin 24):=Finset.univ.erase 2 ×ˢ Finset.univ
   have hI {t} (h : t ∈ I) : t.1 ≠ 2:=(Finset.mem_erase.mp (Finset.mem_product.mp h).1).1
   have lf:=quot_coset_gap_lift hP1 G hGf hF2 Q (by rw [cF];omega) F f1 sF kF I
    (fun t => z1 t.1 t.2) (fun t h => (Z (hI h) t.2).1)
    (fun t => flipStep (P t.2 2) (P t.2 t.1)) (fun t h => (Z (hI h) t.2).2) (C:=88)
    (fun w w0 => by
     have g:=zmod2_twoFlip_gap_gen (q:=12) (by omega) w w0
     rw [c3_fb I (Finset.univ.filter fun p : Fin 12 × Fin 12 => p.1 ≠ p.2)
      (fun t => (P t.2 2,P t.2 t.1)) (fun t h => Finset.mem_filter.mpr
       ⟨by simp,(P t.2).injective.ne (hI h).symm⟩) 2 (fun ⟨a,b⟩ hp => by
       have ab : a ≠ b:=(Finset.mem_filter.mp hp).2
       rw [show (I.filter fun t => (P t.2 2,P t.2 t.1)=(a,b)) =
        (Finset.univ.filter (P · 2=a)).image fun r => ((P r)⁻¹ b,r) by
        ext ⟨j,r⟩;simp only [I,Finset.mem_filter,Finset.mem_product,Finset.mem_erase,
         Finset.mem_univ,and_true,true_and,Finset.mem_image,Prod.mk.injEq,
         Equiv.Perm.inv_eq_iff_eq];exact ⟨fun ⟨_,u,v⟩ => ⟨r,u,v.symm,rfl⟩,by
         rintro ⟨_,u,v,rfl⟩;exact ⟨fun e => ab (by rw [← u, ← e,v]),u,v.symm⟩⟩,
        Finset.card_image_of_injective _ fun _ _ => congrArg Prod.snd,T])
      fun p => ∑ q ∈ Q,(w q - w (flipStep p.1 p.2 q)) ^ 2]
     norm_num at g ⊢; linarith) f hi hz
   have ub:=(Finset.sum_le_sum (s:=Finset.univ.erase (2 : Fin 12)) fun j m =>
    show ∑ r,edgeSqSum n Gf f (z1 j r) ≤ 4*22*22*qtmUnnormDir n Gf f by
     rcases (W j).resolve_left (Finset.mem_erase.mp m).1 with ⟨⟨d,l⟩,_⟩;unfold qtmUnnormDir
     linarith [so3_sum_edgeSqSum_word n hGf f E 1 22 22 _ (fun c h => Nat.lt_succ_of_le (d c h)) l
      (fun _ _ => (List.length_filter_le ..).trans l) fun _ _ _ _ _ => Fin.ext (by omega)]).trans_eq
    (by rw [Finset.sum_const,Finset.card_erase_of_mem (by simp),Finset.card_fin,nsmul_eq_mul])
   rw [Finset.sum_product] at lf;have t:=lf.trans ub;rw [← mul_assoc] at t;norm_num at t
   linarith
 rw [cF] at hC1;have dc : ((List.finRange 12).all fun j => (wMid3 ++ midS1 j ++ midS2 j).all
  fun c => Nat.ble ((codeSh c).1+1) 1)=true:=rfl
 simp only [List.all_eq_true,List.mem_finRange,true_implies,List.all_append,Bool.and_eq_true,
  Nat.ble_eq] at dc
 let gM l:=H ⟨R l,M l⟩
 have m0 {a b}:=c3_sb (k0:=1) gM (fun _ h i => (midEmb_word hn hodd _ h i).1.symm)
  (fun x y => (congrArg H (Subtype.ext (realizeWord_append n E x y))).trans
   (H.map_mul ⟨_,_⟩ ⟨_,_⟩))
  (fun x => (congrArg H (Subtype.ext (realizeWord_inv n E x))).trans (H.map_inv ⟨_,_⟩))
  (dc 0).1.1 (fun j => (dc j).1.2) (fun j => (dc j).2) c3_cm.2 (j1:=a) (j2:=b)
 let uM a b:=midS1 a ++ midS2 (midFind (symEval (symInvW (midS1 a)) (midSymPt b false))).1
 have z2 a b:=N hM3 (hM3 ▸ X.2.1) (fun x y => (pm x y).2) (uM a b)
 have hC2:=alt_step_extend (k:=12) (by omega) (by norm_num) hC1 (fun _ h => h.1) cfG cfN
  H (fun _ h => (all_orbits_even_of_parVec hn _ ((hKcf _).mp h).2.1).2.1 hodd)
  (fun _ h => ⟨(⟨h, ·⟩),(·.2)⟩) 2 26 26 (by norm_num) P T
  (fun a b r => D r*R (symConjW (uM a b) wMid3)*(D r)⁻¹)
  (fun a b r _ _ _ => z2 a b r) (fun a b r u v w => Equiv.ext fun i => by
   have h:=(S ⟨_,cfG (z2 a b r)⟩).2 i false;dsimp only [D,R,Equiv.Perm.mul_apply] at h
   rw [J r i,(S ⟨_,M _⟩).2,
    show midCubHom hn hodd ⟨R _,M _⟩=_ from (m0 u v w).2.2.2,(V r).2] at h
   exact (Prod.mk.inj (midEmb_inj hn hodd h.symm)).1.trans (c3_cy (P r) 2 a b i))
  fun Gf hGf f a b u v w => by
   rcases m0 u v w with ⟨dm,hl,hm,_⟩;unfold qtmUnnormDir
   linarith [so3_sum_edgeSqSum_word n hGf f E 1 26 26 _ dm hl hm fun _ _ _ _ _ =>
    Fin.ext (by omega)]
 rw [mul_assoc,show 2 ^ 11*(Nat.factorial 12 / 2)=Nat.factorial 12*2 ^ 10 by
  norm_num [Nat.factorial],mul_comm] at hC2
 have f24:=Nat.factorial_le (by omega : 12 ≤ 24);let e:=(n / 2)*(n / 2 - 1)+(n / 2 - 1)
 exact c3_mn hC2 (by
  rw [Nat.cast_add e 2,Nat.cast_two,add_mul (e : ℝ) 2,add_assoc ((e : ℝ)*_),two_mul (_*276)]
  exact add_le_add le_rfl (add_le_add (c3_bl (by omega)
   ((show 2 ^ 11 ≤ Nat.factorial 12 by norm_num [Nat.factorial]).trans f24) (by norm_num)
   (by norm_num)) (c3_bl (by norm_num [Nat.factorial]) ((Nat.div_le_self ..).trans f24)
    (by norm_num) (by norm_num))))
private lemma c4_c : ∀{d:ℕ}, 1≤d->(Finset.univ.filter fun r:Fin d=>1≤r.1).card=d-1 := by
 open Finset in
 intro d hd;rw[show univ.filter (fun r:Fin d=>1≤r.1)=univ.erase ⟨0,hd⟩by
  ext;simp only[mem_filter,mem_erase,mem_univ,ne_eq,Fin.ext_iff,true_and,and_true];omega,
  card_erase_of_mem (mem_univ _),card_fin]
private def c4_E (w : List (Fin 36)) (u : Fin 8) := (corFind (symEval w (corSymPt u 0))).1
private lemma c4_v : (∀ a b i, c4_E (a ++ b) i=c4_E a (c4_E b i))∧ ∀ w i, c4_E (symInvW w) (c4_E w
 i)=i∧c4_E w (c4_E (symInvW w) i)=i := by
 open List Nat in
 have v:=corValid_true;have c:((finRange 8).all fun u=>(finRange 3).all fun o=>
  (finRange 3).all fun a=>ble 3 (symCoord a (corSymPt u o)).natAbs)=true:=rfl
 simp only[corValid,all_eq_true,mem_finRange,true_implies,Bool.and_eq_true,beq_iff_eq,ble_eq]at v c
 have g (w:List _):∀ u o,∃ t,symEval w (corSymPt u o)=corSymPt (c4_E w u) t:=by
  induction w with
  | nil=>exact fun _ o=>⟨o,by simp only[c4_E,symEval,foldr_nil,v.1.1]⟩
  | cons x w I=>
    intro u o;rcases I u o with⟨a,p⟩;rcases I u 0 with⟨b,q⟩
    have d z:symEval (x::w) z=symStep x (symEval w z):=rfl;by_cases h:x.1<12
    · have s:∀ z,corSymPt _ _=_:=(v.1.2 ⟨x.1,h⟩).1 (c4_E w u)
      exact⟨_,by rw[c4_E,d,d,p,q,←s a,←s b,v.1.1]⟩
    · have f z:symStep x (corSymPt (c4_E w u) z)=_:=if_neg (by
       have:=c (c4_E w u) z (locAxis (codeLoc x))
       simp only[codeSh,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Fin.ext_iff,
        Fin.val_zero,Fin.val_one];split_ifs<;>omega)
      exact⟨a,by rw[c4_E,d,d,p,q,f,f,v.1.1]⟩
 have A a b i:c4_E (a++b) i=c4_E a (c4_E b i):=let⟨x,p⟩:=g b i 0;let⟨_,q⟩:=g a (c4_E b i) x
  show(corFind (symEval (a++b) _)).1=_ by rw[symEval_append,p,q,v.1.1]
 have H w i:c4_E (symInvW w) (c4_E w i)=i:=by
  rw[←A];simp only[c4_E,symEval_append,symEval_inv,v.1.1]
 refine⟨A,fun w i=>⟨H w i,?_⟩⟩
 rcases Finite.surjective_of_injective (Function.LeftInverse.injective (H w)) i with⟨_,rfl⟩;rw[H]
private def c4_C : ∀{n:ℕ}, (RubikGroup n->Prop)->Prop :=
 fun P=>P 1∧∀ g a b, P a->P b->P (a*b⁻¹)∧P (g⁻¹*a*g)
private def c4_K : ∀{n:ℕ}(P:RubikGroup n->Prop), c4_C P->Subgroup (Equiv.Perm (Sticker n)) :=
 fun P h=>have i{b}p:P b⁻¹ :=by simpa using (h.2 1 1 b h.1 p).1
 {carrier := {x | ∃ m, P ⟨x, m⟩}, one_mem' := ⟨one_mem _, h.1⟩, inv_mem' := fun⟨a, p⟩=>⟨inv_mem a, i
 p⟩,
  mul_mem' := fun⟨a, p⟩ ⟨b, q⟩=>⟨mul_mem a b, by simpa using (h.2 1 ⟨_, a⟩ ⟨_, b⟩⁻¹ p (i q)).1⟩}
private lemma c4_n {n : ℕ} {P} {h : c4_C P} : ∀ g∈RubikGroup n, ∀ k∈c4_K P h, g⁻¹*k*g∈c4_K P h :=
 fun g m _ ⟨x, p⟩=>⟨mul_mem (mul_mem (inv_mem m) x) m, (h.2 ⟨g, m⟩ _ 1 p h.1).2⟩
private lemma c4_A : ∀{n:ℕ}{P Q:RubikGroup n->Prop}, c4_C P->c4_C Q->c4_C fun g=>P g∧Q g :=
 fun p q=>⟨⟨p.1, q.1⟩, fun g a b x y=>
 ⟨⟨(p.2 g a b x.1 y.1).1, (q.2 g a b x.2 y.2).1⟩, (p.2 g a b x.1 y.1).2, (q.2 g a b x.2 y.2).2⟩⟩
private lemma c4_H : ∀{n:ℕ}{M}[Group M](w:RubikGroup n →* M), c4_C (w ·=1) := fun w=>
 ⟨map_one w, fun _ _ _ p q=>by simp[p, q]⟩
private lemma c4_h : ∀{n B:ℕ}(l:2≤n){U:ℝ}, Nat.factorial 24/2=B->
 (12+4*Real.log (Nat.factorial 24))*276=U->(c4_C fun g:RubikGroup n=>parVec l g=fun _=>false)->
 (c4_C fun g:RubikGroup n=>∀ u o, g.1 (corEmb l u o)=corEmb l u o)->let d := n/2
 let c := (if Even n then(d-1)^2 else d*(d-1))+(d-1)
 ∃ h, ChainProp n (c4_K (fun g=>(parVec l g=fun _=>false)∧(∀ u o, g.1 (corEmb l u o)=corEmb l u o)∧
  ∀ o u b, g.1 (midEmb l o u b)=midEmb l o u b) h) (B^c) ((c:ℝ)*U) := by
 classical
 open Finset Equiv Real Nat in
 intro n B l U I W c0 cc d _; let E := if Even n then(d-1)^2 else d*(d-1); let G := RubikGroup n
 have D:1≤d := by omega
 have sA{K}{k:ℕ}(h:ChainProp n K (B^k*(factorial 24/2))
   ((k:ℝ)*U+(12+4*Real.log (factorial 24:ℝ))*276)):ChainProp n K (B^(k+1)) (((k+1:ℕ):ℝ)*U) := by
  rw[pow_succ, show((k+1:ℕ):ℝ)*U=k*U+U by push_cast; ring1]; subst I W; exact h
 have cF{ι:Type}{P:ι->G->Prop}(h:∀ i, c4_C (P i)):c4_C fun g=>∀ i, P i g:=
  ⟨fun i=>(h i).1, fun g a b x y=>⟨fun i=>((h i).2 g a b (x i) (y i)).1,
   fun i=>((h i).2 g a b (x i) (y i)).2⟩⟩
 have cI{p:Prop}{P:p->G->Prop}(h:∀ i, c4_C (P i)):c4_C fun g=>∀ i, P i g := by
  simpa only[c4_C, PLift.forall]using cF fun i:PLift p=>h i.1
 let z0 := symOrbHom l; let z1 := ChainProp n
 let pb (g:G) := (parVec l g=fun _=>false)∧(∀ u o, g.1 (corEmb l u o)=corEmb l u o)∧
  ∀ o u b, g.1 (midEmb l o u b)=midEmb l o u b
 have Y:c4_C pb := c4_A c0<|c4_A cc<|cI fun o=>⟨fun _ _=>rfl, fun g a b p q=>
  ⟨fun u v=>(congrArg a.1 (Perm.inv_eq_iff_eq.mpr (q u v).symm)).trans (p u v), fun u v=>by
   change g.1.symm (a.1 _)=_; rw[(midFl_spec l o g).2, p, ←(midFl_spec l o g).2,
   g.1.symm_apply_apply]⟩⟩
 let s1 t F (x:t≠0) (g:G) := ∀ r (h:1≤r.1), z0 t F r r h (absurd · x) g=1
 have k1 t F (x:t≠0 := by rintro⟨⟩):c4_C (s1 t F x):=
  @cF (Fin d) (fun r g=>∀ h, z0 t F r r h (absurd · x) g=1) fun r=>
   @cI (1≤r.1) (fun h g=>z0 t F r r h (absurd · x) g=1) fun _=>c4_H _
 have rG m w r := cubeRot_norm_rubik l r (realizeWord_mem_rubik n m w)
 let r1 a b w u q:G := ⟨_, rG (mkShMap l a b) (symConjW u w) q⟩
 let O:Finset (Fin d×Fin d) := univ.filter fun p=>1≤p.1.1∧p.1.1<p.2.1
 let M{ι:Type}{P}(J:c4_C P) t F (S:Finset ι) (C:ι->Fin d×Fin d)
   (V:∀ i∈S, 1≤(C i).1.1) (Z:∀ i∈S, t=0->(C i).1.1<(C i).2.1) (Q:ι->Prop):=
  c4_K (fun g=>(pb g∧P g)∧∀ i (m:i∈S), Q i->z0 t F (C i).1 (C i).2 (V i m) (Z i m) g=1)
   ⟨⟨⟨Y.1, J.1⟩, fun _ _ _=>map_one _⟩, fun g a b x y=>
    let u := (c4_A Y J).2 g a b x.1 y.1; have f i m q := (c4_H _).2 g a b (x.2 i m q) (y.2 i m q)
    ⟨⟨u.1, fun i m q=>(f i m q).1⟩, u.2, fun i m q=>(f i m q).2⟩⟩
 have eK{K H c L}(e:∀ x, x∈K↔x∈H) (h:z1 K c L):z1 H c L := SetLike.ext e▸h
 let A (t:Fin 4) := if t=0 then wObl else if t=1 then wWing else if t=2 then wX else wPlus
 have X{ι:Type}{P}(J:c4_C P) (t:Fin 4) F (S:Finset ι) (C:ι->Fin d×Fin d)
   (V:∀ i∈S, 1≤(C i).1.1) (Z:∀ i∈S, t=0->(C i).1.1<(C i).2.1)
   (he:∀ i∈S, t≠0->(C i).2=(C i).1) w (c:ℕ) (hb:z1 (M J t F S C V Z fun _=>True) (B^c) ((c:ℝ)*U))
   (hw:∀ i∈S, ∀ u q, let g := r1 (C i).1 (C i).2 w u q
    (pb g∧P g)∧∀ j (m:j∈S), j≠i->z0 t F _ _ (V j m) (Z j m) g=1)
   (ew:A t=w := by rfl):z1 (c4_K (fun g=>pb g∧P g) (c4_A Y J)) (B^(c+S.card)) (((c+S.card:ℕ):ℝ)*U)
   := by
  have N:∀ T⊆S, z1 (M J t F S C V Z (·∉T))
    (B^(c+T.card)) (((c+T.card:ℕ):ℝ)*U) := fun T=>Finset.induction_on T
   (fun _=>by
    rw[card_empty, add_zero]; exact eK (fun _=>by simp only[notMem_empty, not_false_eq_true]) hb)
   fun i T p q r=>by
    have s := r (mem_insert_self i T); rw[card_insert_of_notMem p, ←add_assoc]
    exact sA (rubik_h24_step l t F (C i).1 (C i).2 (V i s) (Z i s) (he i s)
     false (by rintro⟨⟩) (K₂ :=M J t F S C V Z (·∉insert i T)) (q ((subset_insert i T).trans r))
     (fun _ h=>let⟨x, a, f⟩ := h; ⟨x, a, fun j m y=>f j m fun r=>y (mem_insert_of_mem r)⟩)
     (fun _ x=>x.1) (fun g m _ ⟨x, a, f⟩=>⟨mul_mem (mul_mem (inv_mem m) x) m,
      ((c4_A Y J).2 ⟨g, m⟩ ⟨_, x⟩ 1 a ⟨Y.1, J.1⟩).2,
      fun j h q=>((c4_H _).2 ⟨g, m⟩ ⟨_, x⟩ 1 (f j h q) (map_one _)).2⟩) (fun _ x=>x.2.1.1.1)
     (fun _ h=>by
      rcases h with⟨x, a, f⟩; rw[dif_neg Bool.false_ne_true]; exact⟨fun z=>⟨x, a, fun j m y=>by
       by_cases e:j=i<;>[(subst e; exact z);
        exact f j m fun r=>(mem_insert.mp r).elim e y]⟩, fun⟨_, _, g⟩=>g i s p⟩)
     fun u q=>by
      suffices cubeRot n q*realizeWord n (mkShMap l (C i).1 (C i).2) (symConjW u w)*
        (cubeRot n q)⁻¹∈M J t F S C V Z (·∉insert i T)by
       rw[←ew]at this; fin_cases t<;>exact this
      rcases hw i s u q with⟨a, f⟩
      exact⟨rG _ _ q, a, fun j m y=>f j m fun e=>y (e▸mem_insert_self ..)⟩)
  exact eK (fun _=>exists_congr fun _=>and_iff_left_of_imp fun _ _ m y=>(y m).elim) (N S Subset.rfl)
 have R{P}(J:c4_C P) t (F:t=3->Odd n) (y:t≠0) w{c:ℕ}(b:z1 (c4_K (fun g=>pb g∧P g∧s1 t F y g)
    (c4_A Y (c4_A J (k1 t F y)))) (B^c) ((c:ℝ)*U))
   (g:∀ r, 1≤r.1->∀ u q, let k := r1 r r w u q
    (pb k∧P k)∧∀ x (z:1≤x.1), x≠r->z0 t F x x z (absurd · y) k=1)
   (f:A t=w := by rfl) := c4_c D▸X J t F (univ.filter fun r:Fin d=>1≤r.1) (fun r=>(r, r))
   (fun _ h=>(mem_filter.mp h).2) (fun _ _ h=>(y h).elim) (fun _ _ _=>rfl) w c
   (by refine eK ?_ b; exact fun _=>exists_congr fun _=>
    ⟨fun⟨a, b, f⟩=>⟨⟨a, b⟩, fun r h _=>f r (mem_filter.mp h).2⟩,
     fun⟨⟨a, b⟩, f⟩=>⟨a, b, fun r h=>f r (mem_filter.mpr ⟨mem_univ r, h⟩) trivial⟩⟩)
   (fun r V u q=>let z := g r (mem_filter.mp V).2 u q
    ⟨z.1, fun x m=>z.2 x (mem_filter.mp m).2⟩) f
 have i := base_words_pure_op l _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl; have b :=
 base_words_shCount_even
 have T:c4_C fun g=>∀ o, s1 3 (fun _=>o) (by rintro⟨⟩) g := cI fun o=>k1 3 (fun _=>o)
 have Q{p}(h:p∈O) := (mem_filter.mp h).2
 have hO := X (c4_A (c4_A T (k1 1 (by rintro⟨⟩))) (k1 2 (by rintro⟨⟩))) 0 (by rintro⟨⟩) O id
  (fun _ h=>(Q h).1) (fun _ h _=>(Q h).2) (fun _ _ h=>(h rfl).elim) wObl O.card
  (by subst I W; exact rubik_step_oblNeg l O Subset.rfl _ (fun _ x=>x.1) c4_n fun _=>
    exists_congr fun _=>⟨fun⟨⟨a, ⟨x, y⟩, z⟩, f⟩=>⟨a, fun r h=>⟨y r h, z r h, fun o=>x o r h⟩,
     fun r s u v=>let m := mem_filter.mpr ⟨mem_univ (r, s), u, v⟩; ⟨f _ m trivial, (absurd m ·)⟩⟩,
     fun⟨a, f, g⟩=>⟨⟨a, ⟨fun o r h=>(f r h).2.2 o, fun r h=>(f r h).1⟩, fun r h=>(f r h).2.1⟩,
      fun p m _=>(g p.1 p.2 (Q m).1 (Q m).2).1⟩⟩)
  fun p m u q=>let⟨r, s⟩ := Q m; let g := r1 p.1 p.2 wObl u q
   let h := rubik_oblNeg_raw_p l p r s u q wObl (i.1 p.1 p.2 r s) g rfl
   ⟨⟨⟨parVec_rot_conj_even l _ u wObl q b.1 g rfl, h.1⟩, ⟨fun o x y=>(h.2.1 x y).2.2 o,
    fun x y=>(h.2.1 x y).1⟩, fun x y=>(h.2.1 x y).2.1⟩, fun y z=>(h.2.2 y.1 y.2 (Q z).1 (Q z).2).1⟩
 have hX := R (c4_A T (k1 1 (by rintro⟨⟩))) 2 (by rintro⟨⟩) (by rintro⟨⟩) wX hO fun r m u q=>
  let h := rubik_x_word_mem l r u q wX b.2.1 (i.2.1 r m) (r1 r r wX u q) rfl
  ⟨⟨h.1, fun o x y=>(h.2 x y).2.2 o, fun x y=>(h.2 x y).1⟩, fun x y=>(h.2 x y).2.1⟩
 have sq:O.card+O.card+(d-1)=(d-1)^2 := by
  have o:2*O.card=_ := rubik_oblFin_card d D; generalize O.card=k at o ⊢
  rcases(by omega:d=1∨2≤d)with e|e<;>[(rw[e]at o ⊢;omega); (zify[e, D]at o ⊢;linarith)]
 have a := R T 1 (by rintro⟨⟩) (by rintro⟨⟩) wWing (sq▸hX) fun r m u q=>
  let h := rubik_wing_word_mem l r u q wWing b.2.2.1 (i.2.2.1 r m) (r1 r r wWing u q) rfl
  ⟨⟨h.1, fun o x y=>(h.2 x y).2 o⟩, fun x y=>(h.2 x y).1⟩
 have hP:z1 (c4_K pb Y) (B^(E+(d-1))) (((E+(d-1):ℕ):ℝ)*U) := by
  rcases even_or_odd n with e|o
  · simp only[E, e, ite_true]
    exact eK (fun _=>exists_congr fun _=>by simp[not_odd_iff_even.mpr e]) a
  · have q:(d-1)^2+(d-1)=d*(d-1) := by cases d<;>[omega; (dsimp; ring1)]
    have h := R (P := fun _=>True) ⟨trivial, by simp⟩ 3 (fun _=>o) (by rintro⟨⟩) wPlus
     (eK (fun _=>exists_congr fun _=>and_congr_right fun _=>⟨fun f=>⟨trivial, f o⟩, fun f _=>f.2⟩)
      (q▸a)) fun r m u x=>
      let y := rubik_plus_word_mem l o r u x wPlus b.2.2.2 (i.2.2.2.1 o r m) (r1 r r wPlus u x) rfl
      ⟨⟨y.1, trivial⟩, y.2⟩
    simp only[E, not_even_iff_odd.mpr o, ite_false]
    exact eK (fun _=>exists_congr fun _=>and_iff_left trivial) h
 exact⟨Y, hP⟩
private lemma c4_g : ∀{n c:ℕ}(l:2≤n){L x},
 (∀ a:RubikGroup n, ∀ r, parVec l a⁻¹ r=parVec l a r)->
 ChainProp n (c4_K (parVec l ·=fun _=>false) x) c L->ChainProp n (RubikGroup n) (c*2^(n/2))
  (L+(12+4*Real.log ((2^(n/2):ℕ):ℝ))*(1/24)) := by
 classical
 open Finset in
 intro n c l L x I P;let G:=RubikGroup n;let M:=qtmMove_mem_rubik n
 let F y:=if h:y∈G then parVec l ⟨y,h⟩else fun _=>false
 have Q:(univ:Finset (Fin (n/2)->Bool)).card=2^(n/2):=by simp
 have D k (_:k∈G):F k∈(univ:Finset (Fin (n/2)->Bool)):=mem_univ _
 have E (v:Fin (n/2)->Bool) (_:v∈univ):∃ k∈G,F k=v:=by
  have:∀ s:Finset (Fin (n/2)),∃ g:G,∀ r,parVec l g r=if r∈s then v r else false:=
   Finset.induction ⟨1,by simp[parVec_one]⟩ fun a s h ⟨g,e⟩=>
    ⟨(if v a then⟨_,M a 0⟩else 1)*g,fun r=>by
     rw[parVec_mul,e];by_cases q:r=a<;>[subst r;skip]<;>cases v a<;>simp[*,parVec_qtm,parVec_one]⟩
  rcases this univ with⟨g,h⟩;exact⟨g.1,g.2,(dif_pos g.2).trans (funext fun r=>by simpa using h r)⟩
 have H a (p:a∈G) b (q:b∈G):F a=F b↔a⁻¹*b∈c4_K _ x:=by
  have w r:parVec l ⟨a⁻¹*b,mul_mem (inv_mem p) q⟩ r=xor (parVec l ⟨a,p⟩ r) (parVec l ⟨b,q⟩ r):=
   (parVec_mul l ⟨a,p⟩⁻¹ ⟨b,q⟩ r).trans (by rw[I])
  simp only[F,dif_pos p,dif_pos q];exact⟨fun h=>⟨mul_mem (inv_mem p) q,funext fun r=>by simp[w,h]⟩,
   fun⟨_,h⟩=>funext fun r=>by have:=congrFun h r;rw[w]at this;simpa using this⟩
 have e:c4_K _ x≤G:=fun _ y=>y.1;have J:2≤(univ:Finset (Fin (n/2)->Bool)).card:=
  Q▸le_trans (by omega) (Nat.pow_le_pow_right (by omega) (show 1≤n/2 by omega))
 rw[←Q];exact chain_extend P e le_rfl (fun _ g _ k=>mul_mem (mul_mem (inv_mem g) k) g)
  univ J F D E H (by norm_num) (by norm_num) fun v _ A B f p q=>by
   have h:=quot_coset_gap_lift e le_rfl A B univ (by omega) F D E H
    (univ:Finset (Fin (n/2)×Fin 12)) (fun t=>qtmMove n t.1 t.2)
    (fun t _=>M t.1 t.2) (fun t=>flipCoord t.1) (fun⟨r,m⟩ _ k h=>by
     have z:=M r m;simp only[F,dif_pos (mul_mem h z),dif_pos h]
     ext i;change parVec l (⟨k,h⟩*⟨_,z⟩) i=flipCoord r _ i
     rw[parVec_mul,parVec_qtm,flipCoord];by_cases c:i=r<;>cases parVec l ⟨k,h⟩ i<;>simp[c])
    (C:=48) (fun u h=>by
     rw[Fintype.sum_prod_type];simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←mul_sum];linarith[hypercube_dirichlet_ge (n/2) u h]) f p q
   unfold qtmUnnormDir;rw[Fintype.sum_prod_type]at h;linarith
private lemma checkStab3_spec {k : ℕ} (eval : List (Fin 36) → Fin k → Fin k)
    (heval_app : ∀ w₁ w₂ i, eval (w₁ ++ w₂) i = eval w₁ (eval w₂ i))
    (heval_inv : ∀ w i, eval (symInvW w) (eval w i) = i)
    (heval_inv' : ∀ w i, eval w (eval (symInvW w) i) = i)
    {w : List (Fin 36)} {s1 s2 : Fin k → List (Fin 36)}
    {a₀ b₀ c₀ : Fin k} {dom L M : ℕ}
    (hc : checkStab3 eval w s1 s2 a₀ b₀ c₀ dom L M = true)
    {j₁ j₂ : Fin k} (hj₁ : j₁ ≠ a₀) (hj₂ : j₂ ≠ a₀) (h12 : j₂ ≠ j₁) :
    let full := symConjW (s1 j₁ ++ s2 (eval (symInvW (s1 j₁)) j₂)) w
    (∀ c ∈ full, (codeSh c).1 < dom) ∧ full.length ≤ L ∧
    (∀ sh : Fin 3, sh.1 < dom → shCount sh full ≤ M) ∧
    (∀ i : Fin k, eval full i = (Equiv.swap a₀ j₁ * Equiv.swap j₁ j₂) i) := by
  simp only [checkStab3, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq, Nat.ble_eq] at hc
  rcases hc with ⟨⟨⟨hw, hs1⟩, hs2⟩, hlen⟩
  rcases (hs1 j₁).resolve_left hj₁ with ⟨h1a, h1b⟩
  set j₂' := eval (symInvW (s1 j₁)) j₂
  have hj₂'a : j₂' ≠ a₀ := fun e => hj₂ (by
    have := congrArg (eval (s1 j₁)) e; rwa [heval_inv', h1a] at this)
  have hj₂'b : j₂' ≠ b₀ := fun e => h12 (by
    have := congrArg (eval (s1 j₁)) e; rwa [heval_inv', h1b] at this)
  rcases ((hs2 j₂').resolve_left (Or.elim · hj₂'a hj₂'b)) with ⟨⟨h2a, h2b⟩, h2c⟩
  rcases ((hlen j₁ j₂').resolve_left fun h => h.elim (Or.elim · hj₁ hj₂'a) hj₂'b) with
    ⟨⟨hdom, hL⟩, hM⟩
  set u := s1 j₁ ++ s2 j₂'
  have hua : eval u a₀ = a₀ := by rw [heval_app, h2a, h1a]
  have hub : eval u b₀ = j₁ := by rw [heval_app, h2b, h1b]
  have huc : eval u c₀ = j₂ := by rw [heval_app, h2c, heval_inv']
  refine ⟨fun c hcf => by have := hdom c hcf; omega, hL,
    fun sh hsh => (hM sh).resolve_left (by omega), fun i => ?_⟩
  have hcw : symConjW u w=u ++ (w ++ symInvW u) := List.append_assoc _ _ _
  rw [hcw, heval_app u, heval_app w, hw]
  set x := eval (symInvW u) i
  have hxi : eval u x=i := heval_inv' u i
  by_cases hxa : x=a₀
  · rw [if_pos hxa, hub, ← hxi, hxa, hua]
    simp [Equiv.swap_apply_of_ne_of_ne hj₁.symm hj₂.symm]
  · by_cases hxb : x=b₀
    · rw [if_neg hxa, if_pos hxb, huc, ← hxi, hxb, hub]
      simp [Equiv.swap_apply_of_ne_of_ne hj₂ h12]
    · by_cases hxc : x=c₀
      · rw [if_neg hxa, if_neg hxb, if_pos hxc, hua, ← hxi, hxc, huc]; simp
      · rw [if_neg hxa, if_neg hxb, if_neg hxc, hxi]
        have h1 : i ≠ a₀ := fun e => hxa (by
          have := congrArg (eval (symInvW u)) (hxi.trans (e.trans hua.symm))
          simpa only [heval_inv] using this)
        have h2 : i ≠ j₁ := fun e => hxb (by
          have := congrArg (eval (symInvW u)) (hxi.trans (e.trans hub.symm))
          simpa only [heval_inv] using this)
        have h3 : i ≠ j₂ := fun e => hxc (by
          have := congrArg (eval (symInvW u)) (hxi.trans (e.trans huc.symm))
          simpa only [heval_inv] using this)
        simp [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
private lemma midFix_of_one {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (x : RubikGroup n) :
    (midCubHom hn hodd x = 1 ∧ midFl hn hodd x = fun _ => false) ↔
      ∀ u b, x.1 (midEmb hn hodd u b) = midEmb hn hodd u b := by
  refine ⟨fun ⟨h1,h2⟩ u b => by rw [(midFl_spec hn hodd x).2,h1,h2];simp,fun h => ?_⟩
  have hc : midCubHom hn hodd x=1:=Equiv.ext fun u =>
    (Prod.mk.inj (midEmb_inj hn hodd (((midFl_spec hn hodd x).2 u false).symm.trans
      (h u false)))).1
  refine ⟨hc,funext fun u => ?_⟩
  have h0:=((midFl_spec hn hodd x).2 u false).symm.trans (h u false)
  rw [hc,Equiv.Perm.coe_one,id_eq,Bool.false_xor] at h0
  exact (Prod.mk.inj (midEmb_inj hn hodd h0)).2
private lemma embSymPt_rhoZ (n : ℕ) (sh : Fin 3 → Fin (n / 2)) (p : ℤ × ℤ × ℤ) :
    rhoZPt (embSymPt n sh p) = embSymPt n sh (rhoZSym p) := by
  ext a;fin_cases a
  · rfl
  · rfl
  · exact (embVal_neg n sh p.2.2).symm
private lemma rubik_chain_main {n : ℕ} (hn : 2 ≤ n) : let d := n / 2
 let A24 := Nat.factorial 24 / 2
 let E := if Even n then (d - 1) ^ 2 else d * (d - 1)
 let Gcard := if Even n then
  Nat.factorial 8 * 3 ^ 7 * (Nat.factorial 24) ^ (d - 1) * A24 ^ ((d - 1) ^ 2)
 else Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 10 * (Nat.factorial 24) ^ (d - 1) * A24 ^
  (d * (d - 1))
 Nat.card (RubikGroup n) = Gcard ∧ Nat.card {g : RubikGroup n //
  (∀ u o, g.1 (corEmb hn u o) = corEmb hn u o) ∧
  (∀ hodd u b, g.1 (midEmb hn hodd u b) = midEmb hn hodd u b) ∧ ∀ (r : Fin d) (hr : 1 ≤ r.1),
  symOrbHom hn 1 (by rintro ⟨⟩) r r hr (by rintro ⟨⟩) g = 1} = A24 ^ E ∧
 ∀ (Gf : Finset (Equiv.Perm (Sticker n))), (∀ g, g ∈ Gf ↔ g ∈ RubikGroup n) → ∀ f :
 Equiv.Perm (Sticker n) → ℝ, ((∑ g ∈ Gf, f g = 0) → ∑ g ∈ Gf, f g ^ 2 ≤ 276 * qtmUnnormDir n Gf f) ∧
 (cosetEnt Gf f 1 ≤ (438000 * (d : ℝ) ^ 2) * (qtmUnnormDir n Gf f / (Gf.card : ℝ))) := by
 classical
 open Finset List Equiv Real Nat in
 intro d Y E C; let G := RubikGroup n; let J := factorial 24; have D:1≤d := by omega
 obtain⟨B, R⟩:∃ x, Y=x := ⟨_, rfl⟩; obtain⟨U, W⟩:∃ x, (12+4*Real.log (J:ℝ))*276=x := ⟨_, rfl⟩
 let z0 := ChainProp n; let z6 := qtmUnnormDir_nonneg n; let H := corTw_spec hn
 let I := corCubHom hn; let z3 := cubeRot_cor_cocycle hn; let Q := corTw hn
 have mo {K c L M} (x : z0 K c L) (h : L ≤ M) : z0 K c M :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1.trans h, fun v p K q w=>
   let z := x.2.2.2.2.2 v p K q w; ⟨z.1, z.2.trans (mul_le_mul_of_nonneg_right h (z6 v w))⟩⟩
 have bB (m:ℕ) (g:ℝ) (f:m≤J := by
    exact le_trans (by norm_num[factorial]) (show factorial 8≤J from factorial_le (by omega)))
   (p:0<m := by norm_num[factorial]) (q:0≤g := by norm_num)
   (r:g≤276 := by norm_num):(12+4*Real.log m)*g≤U := by
  rw[←W]; exact mul_le_mul (by linarith[Real.log_le_log (cast_pos.mpr p) (cast_le.mpr f)]) r q
   (by linarith[Real.log_nonneg (one_le_cast.mpr (factorial_pos 24))])
 have pI (a:G) r:parVec hn a⁻¹ r=parVec hn a r := by
  have := parVec_mul hn a⁻¹ a r; rw[inv_mul_cancel, parVec_one]at this
  cases h1:parVec hn a⁻¹ r<;>cases h2:parVec hn a r<;>simp_all
 let p0 (g:G) := parVec hn g=fun _=>false; have K:c4_C p0 := ⟨parVec_one hn, fun g a b p q=>
  have x:parVec hn a=_ := p; have y:parVec hn b=_ := q
  ⟨funext fun r=>by rw[parVec_mul, pI, x, y]; rfl,
   funext fun r=>by rw[parVec_mul, parVec_mul, pI, x]; cases parVec hn g r<;>rfl⟩⟩
 let q1 (g:G) := ∀ u o, g.1 (corEmb hn u o)=corEmb hn u o
 have cc:c4_C q1 := ⟨fun _ _=>rfl, fun g a b p q=>
  ⟨fun u v=>(congrArg a.1 (Perm.inv_eq_iff_eq.mpr (q u v).symm)).trans (p u v), fun u v=>by
   change g.1.symm (a.1 _)=_; rw[(H g).2, p, ←(H g).2, g.1.symm_apply_apply]⟩⟩
 have mE := cor_mid_words_shCount_even; rcases c4_h hn R W K cc with⟨ch, hP⟩
 let M := if Even n then 1 else factorial 12*2^10; let L := if Even n then E+(d-1)else E+(d-1)+2
 have Kf:z0 (c4_K _ (c4_A K cc)) (M*B^(E+(d-1))) ((L:ℝ)*U) := by
  rcases even_or_odd n with e|o
  · simp only[M, L, e, ite_true, one_mul]
    rw[show c4_K _ (c4_A K cc)=c4_K _ ch from SetLike.ext fun _=>exists_congr fun _=>
     and_congr_right fun _=>(and_iff_left fun o _ _=>(not_odd_iff_even.mpr e o).elim).symm]
    exact hP
  · simp only[M, L, E, not_even_iff_odd.mpr o, ite_false, ←R, ←W]at hP ⊢
    exact rubik_mid_steps hn o _ _ (fun _=>Iff.rfl) (fun _=>Iff.rfl) hP
 have O := stabAllCheck_true; simp only[stabAllCheck, Bool.and_eq_true]at O
 rcases O with⟨⟨⟨⟨⟨⟨⟨⟨_, s3⟩, _⟩, k4⟩, k5⟩, _⟩, sT⟩, _⟩, _⟩
 obtain⟨bT, hT⟩:∃ x, wCort=x := ⟨_, rfl⟩; obtain⟨b3, h3⟩:∃ x, wCor3=x := ⟨_, rfl⟩
 let Z:Fin 3->Fin d := fun _=>⟨0, D⟩; let z5 := realizeWord n Z; let z7 := parVec_rot_symConjW hn Z
 have P w r := cubeRot_norm_rubik hn r (realizeWord_mem_rubik n Z w)
 let z9 := cubeRot n; have sW{v}A f l w p q r :=
  so3_sum_edgeSqSum_word n (Gf := v) A f Z 1 l l w p q r fun _ _ _ _ _=>Fin.ext (by omega)
 let N r := (z3 r).choose; have hp r := (z3 r).choose_spec.choose_spec
 have X c (hc:((finRange 8).all fun a=>((finRange 24).countP fun r=>
   (corFind (so3Sym r (corSymPt c 0))).1==a)==3)=true) a : (univ.filter (N · c=a)).card=3 := by
  simp only[all_eq_true, mem_finRange, true_implies, beq_iff_eq]at hc
  dsimp only[N]; simp_rw[(hp _).1]
  have := list_countP_eq_card fun r=>(corFind (so3Sym r (corSymPt c 0))).1==a
  simp only[beq_iff_eq]at this; exact this.trans (hc a)
 have cj r w (h:∀ c∈w, (codeSh c).1<1) u :
   let t := (z3 r).choose_spec.choose; let y := (N r)⁻¹ u
   let x := corFind (symEval w (corSymPt y 0)); let g:G := ⟨_, P w r⟩
   (I g u, Q g u)=(N r x.1, x.2.1+(t x.1-t y)) := corEmb_inj hn<|by
  let t := (z3 r).choose_spec.choose; let y := (N r)⁻¹ u; have f := corEmb_word hn w h y
  have e := (H ⟨_, P w r⟩).2 u 0; rw[zero_add]at e; refine e.symm.trans ?_
  dsimp only[Perm.mul_apply]; rw[Perm.inv_eq_iff_eq.mpr (show _=cubeRot n r (corEmb hn y (-t y))by
    rw[(hp r).2, neg_add_cancel]; exact congrArg (corEmb hn · 0) ((N r).apply_symm_apply u).symm),
   (H ⟨_, realizeWord_mem_rubik n Z w⟩).2, f.1, f.2, (hp r).2]
  exact congrArg (corEmb hn _) (by ring1)
 let o := c4_K _ (c4_A K (c4_H I)); let S x := if h:x∈RubikGroup n then Q ⟨x, h⟩else 0
 have tM (a b:G) (h:I b=1):Q (a*b)=Q a+Q b := by
  ext u; have s := (H (a*b)).2 u 0; have t := (H b).2 u 0
  dsimp[I]at h; simp only[h, Subgroup.coe_mul, Perm.mul_apply, Perm.coe_one, id_eq, zero_add]at s t
  rw[t, (H a).2]at s; exact(Prod.mk.inj (corEmb_inj hn s)).2.symm.trans (add_comm ..)
 rw[hT]at sT; simp only[all_eq_true, mem_finRange, true_implies, Bool.or_eq_true,
  Bool.and_eq_true, beq_iff_eq, ble_eq]at sT
 let T j r := z9 r*z5 (symConjW (corT1 j) bT)*(z9 r)⁻¹
 have V j (hj:j≠(5:Fin 8)) r:T j r∈o∧∀ k∈o, S (k*T j r)=twistStep (N r 5) (N r j) (S k) := by
  rcases(sT j).resolve_left hj with⟨⟨x, _⟩, y⟩; have v:T j r∈RubikGroup n := P _ r
  have pt u:(I ⟨_, v⟩ u, Q ⟨_, v⟩ u)=(u, twistStep (N r 5) (N r j) 0 u):=
   (cj r _ (fun c h=>lt_succ_of_le (x c h)) u).trans<|Prod.ext (by simp[(y _).1])<|by
    simp only[(y _).1, sub_self, add_zero, (y _).2, twistStep, Pi.zero_apply, zero_add, zero_sub]
    conv_rhs=>rw[show u=N r ((N r)⁻¹ u)from((N r).apply_symm_apply u).symm]
    simp only[(N r).injective.eq_iff]; split_ifs<;>[simp; rfl; simp]
  have c1:I ⟨_, v⟩=1 := Equiv.ext fun u=>(Prod.mk.inj (pt u)).1
  exact⟨⟨v, z7 r _ bT (hT▸mE.2.2.1) ⟨_, v⟩ rfl, c1⟩, fun k ⟨u, _⟩=>by
   simp only[S, dif_pos (mul_mem u v), dif_pos u]
   rw[show(⟨k*T j r, mul_mem u v⟩:G)=⟨k, u⟩*⟨_, v⟩by ext1; rfl, tM _ _ c1]
   ext x; simp only[Pi.add_apply, (Prod.mk.inj (pt x)).2, twistStep, Pi.zero_apply];
   split_ifs<;>ring1⟩
 have cT:(twistSub 8).card=3^7 := twistSub_card 7
 have K1:z0 o (M*B^(E+(d-1))*3^7) (((L+1:ℕ):ℝ)*U) := by
  have e1:c4_K _ (c4_A K cc)≤o := fun _ ⟨h, p, c⟩=>⟨h, p, ((corFix_of_one hn _).mpr c).1⟩
  have m1 k (h:k∈o):S k∈twistSub 8:=
   Finset.mem_filter.mpr ⟨mem_univ _, by simp only[S, dif_pos h.1]; exact(H _).1⟩
  have m2 q (x:q∈twistSub 8):∃ k∈o, S k=q := by
   rcases twistSub_gen 8 q x (card_le_univ _)with⟨l, g, rfl⟩; clear x
   induction l with
   | nil=>exact⟨1, one_mem _, (dif_pos (one_mem _)).trans ((corFix_of_one hn 1).mpr fun _ _=>rfl).2⟩
   | cons p l f=>
     rcases f (fun _ h=>g _ (mem_cons_of_mem _ h))with⟨x, y, s⟩
     obtain⟨r, w⟩ := card_pos.mp (by rw[X 5 k5 p.1]; omega); have e := (Finset.mem_filter.mp w).2
     have h:(N r)⁻¹ p.2≠5 := fun h=>g p mem_cons_self (by simp[←e, ←h])
     exact⟨_, mul_mem y (V _ h r).1, by
      rw[(V _ h r).2 x y, s, e]; exact congrArg (twistStep _ · _) ((N r).apply_symm_apply _)⟩
  have m3 a (p:a∈o) b (q:b∈o):S a=S b↔a⁻¹*b∈c4_K _ (c4_A K cc) := by
   obtain⟨u, v, w⟩ := mul_mem (inv_mem p) q; have m := tM ⟨a, p.1⟩ ⟨_, u⟩ w
   rw[show(⟨a, p.1⟩:G)*⟨_, u⟩=⟨b, q.1⟩by ext1; simp]at m
   simp only[S, dif_pos p.1, dif_pos q.1, m, left_eq_add]
   exact⟨fun h=>⟨u, v, (corFix_of_one hn _).mp ⟨w, h⟩⟩, fun⟨_, _, h⟩=>((corFix_of_one hn _).mpr
   h).2⟩
  refine mo (cT▸chain_extend Kf e1 (fun _ x=>x.1) c4_n (twistSub 8) (by rw[cT]; omega) S m1 m2 m3
   (invG := 968/9) (by norm_num) (by norm_num) fun v _ A B f p q=>by
    let W:Finset (Fin 8×Fin 24) := univ.erase 5 ×ˢ univ
    have j{t}(h:t∈W):t.1≠5 := (mem_erase.mp (Finset.mem_product.mp h).1).1
    have hr := quot_coset_gap_lift e1 (fun _ x=>x.1) A B (twistSub 8) (by rw[cT]; omega) S m1 m2 m3
     W
     (fun t=>T t.1 t.2) (fun t h=>(V t.1 (j h) t.2).1) (fun t=>twistStep (N t.2 5) (N t.2 t.1))
     (fun t h=>(V t.1 (j h) t.2).2) (C := 126) (fun u h0=>by
      have g := zmod3_twoTwist_gap_gen (q := 8) (by omega) u h0
      let F a b := ∑ q∈twistSub 8, (u q-u (twistStep a b q))^2
      have:∑ t∈W, F (N t.2 5) (N t.2 t.1)=3*∑ a, ∑ b∈univ.erase a, F a b := by
       dsimp only[W]; rw[sum_product, sum_comm, ←sum_fiberwise univ (N · 5), mul_sum]
       refine sum_congr rfl fun a _=>(sum_congr rfl fun r h=>show _=∑ b∈univ.erase a, F a b by
        rw[←(Finset.mem_filter.mp h).2]; exact sum_equiv (N r) (by simp) fun _ _=>rfl).trans ?_
       rw[sum_const, X 5 k5, nsmul_eq_mul, Nat.cast_ofNat]
      rw[this]; rw[sum_filter, Fintype.sum_prod_type, sum_congr rfl fun a _=>show _=∑ b∈univ.erase
       a,
       F a b by rw[←sum_filter]; exact sum_congr (by ext; simp[eq_comm]) fun _ _=>rfl]at g
      refine(Eq.trans_le ?_ (mul_le_mul_of_nonneg_left g (by norm_num:(0:ℝ)≤336))).trans_eq
       ?_<;>(rw[←mul_assoc]; exact congrArg (·*_) (by norm_num))) f p q
    rw[sum_product]at hr; have hr := hr.trans (sum_le_sum fun j h=>
     show ∑ r, edgeSqSum n v f (T j r)≤1936*qtmUnnormDir n v f by
      rcases(sT j).resolve_left (mem_erase.mp h).1 with⟨⟨x, l⟩, _⟩
      unfold qtmUnnormDir; linarith[sW A f 22 _ (fun c h=>lt_succ_of_le (x c h)) l
       fun _ _=>(length_filter_le ..).trans l])
    rw[sum_const, card_erase_of_mem (mem_univ _), Finset.card_fin, nsmul_eq_mul]at hr
    norm_num at hr; linarith) (by push_cast; linarith[bB (3^7) (968/9)])
 rw[h3]at s3; have hC{a b}(p:a≠4) (q:b≠4) (r:b≠a):=
  checkStab3_spec c4_E c4_v.1 (fun w i=>(c4_v.2 w i).1) (fun w i=>(c4_v.2 w i).2) s3 p q r
 let c := factorial 8/2; have Kp:z0 (c4_K p0 K) (M*B^(E+(d-1))*3^7*c) (((L+2:ℕ):ℝ)*U) := by
  refine mo (alt_step_extend (k := 8) (K₂ :=c4_K p0 K) (by omega) (by norm_num) K1
   (fun _ ⟨x, y, _⟩=>⟨x, y⟩) (fun _ ⟨x, _⟩=>x) c4_n I
   (fun _ ⟨_, y⟩=>(all_orbits_even_of_parVec hn _ y).1) (fun _ ⟨x, y⟩=>⟨fun h=>⟨x, y, h⟩, fun⟨_, _,
   h⟩=>h⟩)
   4 20 20 (by norm_num) N (X 4 k4)
   (fun a b r=>z9 r*z5 (symConjW (corS1 a++corS2 (c4_E (symInvW (corS1 a)) b)) b3)*(z9 r)⁻¹)
   (fun _ _ r _ _ _=>⟨P _ r, z7 r _ b3 (h3▸mE.2.2.2) ⟨_, P _ r⟩ rfl⟩)
   (fun a b r p q s=>Equiv.ext fun u=>by
    rcases hC p q s with⟨x, _, _, v⟩
    refine(Prod.mk.inj (cj r _ x u)).1.trans ?_; change N r (c4_E _ _)=_
    have g{i}x z w:N r (@swap _ i x z w)=@swap _ i (N r x) (N r z) (N r w) := by
     simp only[swap_apply_def, (N r).injective.eq_iff]; split_ifs<;>rfl
    simp only[v, Perm.mul_apply, g, show N r ((N r)⁻¹ u)=u from(N r).apply_symm_apply u])
   fun v A f _ _ p q s=>by
    rcases hC p q s with⟨x, l, m, _⟩
    unfold qtmUnnormDir; linarith[sW A f 20 _ x l m]) ?_
  push_cast; linarith[bB (factorial 8/2) ((8-1:ℕ)*20*20/36)]
 have Gt := c4_g hn pI Kp
 refine⟨Gt.2.2.1.trans ?_, rubik_kcent_card hn (by rw[←R]at hP; exact hP.2.2.1), fun v A f=> ?_⟩
 · have dv k (h:2≤k := by omega):2*(factorial k/2)=factorial k:=
    Nat.mul_div_cancel' (dvd_factorial (by omega) h)
   rw[pow_add, show 2^d=2*2^(d-1)by rw[←_root_.pow_succ', Nat.sub_add_cancel D], show
    M*(B^E*B^(d-1))*3^7*c*(2*2^(d-1))=2*c*3^7*M*(2*B)^(d-1)*B^E by rw[mul_pow]; ring1,
    dv 8, show 2*B=J by rw[←R]; exact dv 24, ←R]; dsimp only[C, M, E, J]; split_ifs<;>ring1
 · have b g (h:g∈RubikGroup n) (w:_->ℝ):∑ k∈v, w (g*k)=∑ k∈v, w k:=
    sum_equiv (Equiv.mulLeft g) (by simp[A, mul_mem_cancel_left h]) fun _ _=>rfl
   rcases Gt.2.2.2.2.2 v A v A f with⟨p, q⟩; rw[sum_congr rfl fun g h=>show _=cosetEnt v f 1 by
    have e w := (b g ((A g).mp h) w).trans (b 1 (one_mem _) w).symm; unfold cosetEnt; rw[e (f ·^2)]
    exact congrArg (_*·) (e fun x=>f x^2*Real.log (f x^2/_)), sum_const, nsmul_eq_mul]at q
   refine⟨fun h=>p fun g m=>(b g m f).trans h, by
    rw[div_eq_mul_inv, ←mul_assoc, ←div_eq_mul_inv,
     le_div_iff₀ (cast_pos.mpr (card_pos.mpr ⟨1, (A 1).mpr (one_mem _)⟩)), mul_comm]
    exact q.trans (mul_le_mul_of_nonneg_right
     (by rw[←W]; simpa only[L, E, even_iff]using rubik_ltop_bound hn) (z6 v f))⟩
private def symFacePt (p : ℤ × ℤ × ℤ) : Fin 6 :=
 if p.1 = -4 then 0 else if p.1 = 4 then 1 else if p.2.1 = -4 then 2 else if p.2.1 = 4 then 3
 else if p.2.2 = -4 then 4 else 5
private lemma c4_e {n : ℕ} : ∀(_:2≤n) (s:Fin 3->Fin (n/2)) (p:ℤ×ℤ×ℤ),
 faceColor n (embSymPt n s p)=symFacePt p := by
 intro h s p;have:=(s 1).2;have:=(s 2).2
 have f v:(embVal n s v=-n↔v=-4)∧(embVal n s v=n↔v=4):=by unfold embVal depthVal;split_ifs<;>omega
 simp only[faceColor,symFacePt,embSymPt,(f _).1,(f _).2]
private lemma faceColor_embSymPt {n : ℕ} (hn : 2 ≤ n) (shMap : Fin 3 → Fin (n / 2)) {p : ℤ × ℤ × ℤ}
 (hp : |p.1| ≤ 4 ∧ |p.2.1| ≤ 4 ∧ |p.2.2| ≤ 4) : faceColor n (embSymPt n shMap p) = symFacePt p :=
 let _ := hp; c4_e hn shMap p
private def antiFace : Fin 6 → Fin 6
 | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
private lemma antiFace_invol (c : Fin 6) : antiFace (antiFace c) = c := by fin_cases c <;> rfl
private lemma card_color_match_parity {col₁ col₂ : Fin 24 → Fin 6} (h1 : ∀ c : Fin 6,
 (Finset.univ.filter fun i : Fin 24 => col₁ i = c).card = 4) (h2 : ∀ c : Fin 6, (Finset.univ.filter
 fun i : Fin 24 => col₂ i = c).card = 4) (b : Bool) : (Finset.univ.filter fun σ : Equiv.Perm
 (Fin 24) => isOddPerm σ = b ∧ ∀ i, col₁ (σ i) = col₂ i).card = 24 ^ 6 / 2 := by
 classical
 open Finset Equiv Fintype in
 have K (f:Fin 24->Fin 6) (hf:∀ c,(univ.filter (f ·=c)).card=4) :
   ∃ e:Fin 6×Fin 4 ≃ Fin 24,∀ x,f (e x)=x.1:=
  let g c:=(Fintype.equivFinOfCardEq ((Fintype.card_subtype (f ·=c)).trans (hf c))).symm
  ⟨(sigmaEquivProd ..).symm.trans ((sigmaCongrRight g).trans (sigmaFiberEquiv f)),
   fun x=>(g x.1 x.2).2⟩
 rcases K col₁ h1 with⟨a,p⟩;rcases K col₂ h2 with⟨d,q⟩
 let S:=univ.filter fun s:Perm (Fin 24)=>∀ i,col₁ (s i)=col₂ i
 let F (t:Fin 6->Perm (Fin 4)):Perm (Fin 24):=
  (d.symm.trans ⟨fun x=>(x.1,t x.1 x.2),fun x=>(x.1,(t x.1).symm x.2),
   fun _=>by simp,fun _=>by simp⟩).trans a
 have:S.card=24^6:=by
  rw[show S=univ.image F from Finset.ext fun s=>⟨fun h=>by
    let r:=(d.trans s).trans a.symm
    have f x:(r x).1=x.1:=by simpa[r,←p (a.symm _),q]using (mem_filter.mp h).2 (d x)
    refine mem_image.mpr ⟨fun c=>ofBijective (fun x=>(r (c,x)).2)
     (Finite.injective_iff_bijective.mp fun x y e=>
      (Prod.mk.inj (r.injective (Prod.ext ((f (c,x)).trans (f (c,y)).symm) e))).2),
     mem_univ _,Equiv.ext fun i=>let y:=d.symm i
      (congrArg a (Prod.ext (f y).symm rfl:(y.1,(r y).2)=r y)).trans
      ((a.apply_symm_apply _).trans (congrArg s (d.apply_symm_apply i)))⟩,
   fun h=>let⟨_,_,e⟩:=mem_image.mp h;e▸by simp[S,F,p,←q (d.symm _)]⟩,
   card_image_of_injective _ fun _ _ h=>funext fun c=>Equiv.ext fun x=>
    by simpa[F]using Equiv.congr_fun h (d (c,x)),card_univ]
  simp only[Fintype.card_pi,card_perm,Fintype.card_fin,prod_const];norm_num
 let w:=swap (a (0,0)) (a (0,1))
 have H i:col₁ (w i)=col₁ i:=by simp only[w,swap_apply_def];split_ifs<;>simp_all
 have:(S.filter (isOddPerm ·=true)).card=(S.filter (isOddPerm ·=false)).card:=
  card_equiv (Equiv.mulLeft w) fun s=>by
   simp only[mem_filter,S,mem_univ,true_and,isOddPerm_mul,coe_mulLeft,
    Perm.mul_apply,H,show isOddPerm w=true by
     rw[isOddPerm,Perm.sign_swap (a.injective.ne (ne_of_apply_ne (·.2.1) (by simp)))];rfl]
   cases isOddPerm s<;>simp
 have P:=card_filter_add_card_filter_not (s:=S) (isOddPerm ·=true)
 rw[show univ.filter _=S.filter (isOddPerm ·=b)by ext;simp[S,and_comm]]
 simp only[Bool.not_eq_true]at P;cases b<;>omega
private def c4_s (v : ℤ) :=
 if v=4 then 3 else if v=-4 then -3 else if v=3 then 4 else if v=-3 then -4 else v
private def c4_W (p : ℤ × ℤ × ℤ) := (c4_s p.1, c4_s p.2.1, c4_s p.2.2)
private lemma c4_w {n : ℕ} : ∀(b:2≤n) (r:Fin (n/2)) (d:1≤r.1) (i:Fin 24),
 (fun a=>wingSwapVal n ((symOrbEmb b 1 (by simp) r r d (by simp) i).1 a))=
 embSymPt n (mkShMap b r r) (c4_W (symOrb 1 i)) := by
 intro b r d i;have:=r.2
 have f v:wingSwapVal n (embVal n (mkShMap b r r) v)=embVal n (mkShMap b r r) (c4_s v):=by
  by_cases h:v=4∨v=-4∨v=3∨v=-3
  · rcases h with rfl|rfl|rfl|rfl<;>
     (norm_num[c4_s,embVal];dsimp only[wingSwapVal,depthVal];split_ifs<;>omega)
  · rw[show c4_s v=v by unfold c4_s;split_ifs<;>omega]
    generalize z:embVal n (mkShMap b r r) v=x;have : -(n:ℤ)+1<x∧x<n-1:=by
     rw[←z];simp only[embVal,mkShMap,depthVal];split_ifs<;>omega
    unfold wingSwapVal;split_ifs<;>omega
 ext a;fin_cases a<;>exact f _
private def c4_k : Bool := let a := symOrb; let r := List.finRange; let f := symFacePt; let B :=
  [false, true]
 let w k := (f (a 1 k), f (c4_W (a 1 k)))
 ((r 8).all fun u=>(r 8).all fun v=>(r 3).all fun t=>((u, t)==(v, 0)) ||
  !((r 3).all fun o=>f (corSymPt v ⟨(o.1+t.1) % 3, by omega⟩)==f (corSymPt u o))) &&
 ((r 12).all fun u=>(r 12).all fun v=>B.all fun t=>((u, t)==(v, false)) ||
  !(B.all fun b=>f (midSymPt v (xor b t))==f (midSymPt u b))) &&
 ((r 24).all fun i=>(r 24).all fun j=>(i==j)||(w i != w j)) &&
 ([a 0, a 2, a 3, rhoZSym ∘ a 0].all fun p=>(r 6).all fun c=>((r 24).countP fun i=>f (p i)==c)==4)
private def centIdxFinset (n : ℕ) : Finset (Fin 3 × Fin (n / 2) × Fin (n / 2)) :=
 Finset.univ.filter fun q => (1 ≤ q.2.1.1) ∧ ((q.1 = 0 ∧ q.2.1.1 < q.2.2.1) ∨
 (q.1 = 1 ∧ q.2.1.1 < q.2.2.1) ∨ (q.1 = 2 ∧ (q.2.2 = q.2.1 ∨ (n % 2 = 1 ∧ q.2.2.1 = 0))))
private lemma card_strict_pairs (m : ℕ) :
 (Finset.univ.filter fun p : Fin m × Fin m => p.1.1 < p.2.1).card = m * (m - 1) / 2 := by
 open Finset in
 rw[card_filter,Fintype.sum_prod_type,sum_comm]
 simp_rw[←card_filter,show ∀ j:Fin m,univ.filter (·.1<j.1)=Iio j from fun _=>ext
  fun _=>by simp only[mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def],Fin.card_Iio]
 exact(Fin.sum_univ_eq_sum_range id m).trans (sum_range_id m)
private lemma c4_i : ∀{n:ℕ}, 2≤n->(centIdxFinset n).card=if Even n then(n/2-1)^2 else
 n/2*(n/2-1) := by
 open Finset Nat in
 intro n hn;let d:=n/2;have D:1≤d:=by omega
 unfold centIdxFinset;rw[card_filter,Fintype.sum_prod_type,Fin.sum_univ_three]
 simp only[Fin.reduceEq,true_and,false_and,or_false,false_or,←card_filter,←Nat.two_mul]
 rw[rubik_oblFin_card d D,show(univ.filter fun p:Fin d×Fin d=>
   1≤p.1.1∧(p.2=p.1∨n % 2=1∧p.2.1=0)).card=(d-1)*(1+n % 2)by
  rw[card_filter,Fintype.sum_prod_type,←c4_c D,←smul_eq_mul,←sum_const,sum_filter]
  refine sum_congr rfl fun r _=> ?_;by_cases h:1≤r.1<;>[skip;simp[h]]
  simp only[h,true_and,ite_true,←card_filter]
  rw[show univ.filter (fun s:Fin d=>s=r∨n % 2=1∧s.1=0)=if n % 2=1 then{r,⟨0,D⟩}else{r}by
   ext;by_cases m:n % 2=1<;>simp[m,Fin.ext_iff]]
  rcases mod_two_eq_zero_or_one n with m|m<;>[simp[m];
   simp[m,card_pair (Fin.ne_of_val_ne (by dsimp;omega):r≠⟨0,D⟩)]],←mul_add]
 change _=if Even n then(d-1)^2 else d*(d-1)
 rcases even_or_odd n with m|m<;>[simp only[m,even_iff.mp m,ite_true,sq];
  simp only[not_even_iff_odd.mpr m,odd_iff.mp m,ite_false,mul_comm d]]<;>
  (rcases eq_or_ne d 1 with e|_<;>[simp[e];(congr 1;omega)])
private def isCenterElem {n : ℕ} (hn : 2 ≤ n) (g : RubikGroup n) : Prop :=
 (∀ u o, g.1 (corEmb hn u o) = corEmb hn u o) ∧
 (∀ hodd u b, g.1 (midEmb hn hodd u b) = midEmb hn hodd u b) ∧
 ∀ (r : Fin (n / 2)) (hr : 1 ≤ r.1), symOrbHom hn 1 (by simp) r r hr (by simp) g = 1
private lemma isCenterElem_parVec {n : ℕ} (hn : 2 ≤ n) {g : RubikGroup n}
 (hg : isCenterElem hn g) : parVec hn g = fun _ => false := by
 ext r;unfold parVec;split_ifs with h
 · simp[((corFix_of_one hn g).mpr hg.1).1,isOddPerm]
 · simp[hg.2.2 r (by omega),isOddPerm]
private noncomputable def centProj {n : ℕ} (hn : 2 ≤ n)
 (g : {g : RubikGroup n // isCenterElem hn g}) (q : centIdxFinset n) : alternatingGroup (Fin 24) :=
 have hq := (Finset.mem_filter.mp q.2).2
 have hev := all_orbits_even_of_parVec hn g.1 (isCenterElem_parVec hn g.2)
 if h0 : q.1.1 = 0 then
  have hrs : q.1.2.1.1 < q.1.2.2.1 := by rcases hq.2 with h | h | h <;> simp_all
  ⟨symOrbHom hn 0 (by simp) q.1.2.1 q.1.2.2 hq.1 (fun _ => hrs) g.1,
   (hev.2.2.2 q.1.2.1 q.1.2.2 hq.1 hrs).1⟩
 else if h1 : q.1.1 = 1 then
  have hrs : q.1.2.1.1 < q.1.2.2.1 := by rcases hq.2 with h | h | h <;> simp_all
  ⟨oblNegHom hn q.1.2.1 q.1.2.2 hq.1 hrs g.1, (hev.2.2.2 q.1.2.1 q.1.2.2 hq.1 hrs).2⟩
 else if he : q.1.2.2 = q.1.2.1 then
  ⟨symOrbHom hn 2 (by simp) q.1.2.1 q.1.2.1 hq.1 (by simp) g.1, (hev.2.2.1 q.1.2.1 hq.1).2.1⟩
 else
  have hodd : Odd n := by
   have hm : n % 2 = 1 := by rcases hq.2 with h | h | ⟨_, h | ⟨h, _⟩⟩ <;> simp_all
   exact ⟨n / 2, by omega⟩
  ⟨symOrbHom hn 3 (fun _ => hodd) q.1.2.1 q.1.2.1 hq.1 (by simp) g.1,
   (hev.2.2.1 q.1.2.1 hq.1).2.2 hodd⟩
private lemma centProj_bij {n : ℕ} (hn : 2 ≤ n) : Function.Bijective (centProj hn) := by
 classical
 open Finset Fintype Equiv in
 refine(bijective_iff_injective_and_card _).mpr ⟨fun a b E=>Subtype.ext<|eq_of_mul_inv_eq_one ?_,?_⟩
 · have A (w:_ →* Perm (Fin 24)) (h:w a.1=w b.1):w (a.1*b.1⁻¹)=1:=by simp[h]
   have F{s}(p:a.1.1 s=s) (q:b.1.1 s=s):(a.1*b.1⁻¹).1 s=s:=
    (congrArg a.1.1 (Perm.inv_eq_iff_eq.mpr q.symm)).trans p
   have c:=(corFix_of_one hn _).mpr fun u o=>F (a.2.1 u o) (b.2.1 u o)
   have q x h:=congrArg Subtype.val (congrFun E ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
   exact rubik_eq_one_of_orbits hn _ c.1 c.2
    (fun o=>(midFix_of_one hn o _).mpr fun u x=>F (a.2.2.1 o u x) (b.2.2.1 o u x))
    (fun r s=>A _ ((a.2.2.2 r s).trans (b.2.2.2 r s).symm))
    (fun r s=>A _ (by simpa[centProj]using q (2,r,r) ⟨s,by simp⟩)) (fun o r s=>A _ (by
     let z:Fin (n/2):=⟨0,by omega⟩;have N:z≠r:=Fin.ne_of_val_ne (by dsimp[z];omega)
     simpa[centProj,N]using q (2,r,z) ⟨s,by simp[z,Nat.odd_iff.mp o]⟩))
    (fun r s u v=>A _ (by simpa[centProj]using q (0,r,s) ⟨u,by simp[v]⟩))
    fun r s u v=>A _ (by simpa[centProj]using q (1,r,s) ⟨u,by simp[v]⟩)
 · rw[←Nat.card_eq_fintype_card,show Nat.card {g // isCenterElem hn g}=_ from
    (rubik_chain_main hn).2.1,card_fun,card_alt_fin (by omega),card_coe,c4_i hn]
private def centCol (q : Fin 3 × ℕ × ℕ) (i : Fin 24) : Fin 6 :=
 if q.1 = 0 then symFacePt (symOrb 0 i) else if q.1 = 1 then symFacePt (rhoZSym (symOrb 0 i))
 else if q.2.2 = q.2.1 then symFacePt (symOrb 2 i) else symFacePt (symOrb 3 i)
private lemma centCol_four (q : Fin 3 × ℕ × ℕ) (c : Fin 6) :
 (Finset.univ.filter fun i : Fin 24 => centCol q i = c).card = 4 := by
 have h:c4_k=true:=rfl;rw[c4_k,Bool.and_eq_true]at h;have h:=h.2
 open List in
 simp only[all_eq_true,mem_cons,not_mem_nil,or_false,mem_finRange,true_implies,beq_iff_eq]at h
 unfold centCol;split_ifs<;>simpa only[beq_iff_eq]using
  (list_countP_eq_card _).trans (h _ (by simp[Function.comp_def]) c)
private lemma colorStab_iff {n : ℕ} (hn : 2 ≤ n) (g : RubikGroup n) : colorStep n (solvedColoring n)
 g.1 = solvedColoring n ↔ ∃ hg : isCenterElem hn g, ∀ (q : centIdxFinset n) (i : Fin 24), centCol
 (q.1.1, q.1.2.1.1, q.1.2.2.1) ((centProj hn ⟨g, hg⟩ q).1 i) = centCol (q.1.1, q.1.2.1.1, q.1.2.2.1)
 i := by
 open Finset List in
 let S:=solvedColoring n;let z0:=embSymPt n;let D:Fin (n/2):=⟨0,by omega⟩
 have O r s l w i:S (oblNegEmb hn r s l w i)=symFacePt (rhoZSym (symOrb 0 i)):=
  (congrArg (faceColor n) (embSymPt_rhoZ ..)).trans (c4_e hn _ _)
 refine⟨fun C=> ?_,fun⟨hg,L⟩=>funext fun st=> ?_⟩
 · have P:=congrFun C;have H:c4_k=true:=rfl
   simp only[c4_k,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,all_eq_true,mem_finRange,true_implies,beq_iff_eq,bne_iff_ne,Prod.mk.injEq]at H
   rcases H with⟨⟨⟨K,M⟩,W⟩,_⟩;have Q{e:Fin 24->Sticker n}{p:_->_}(h:∀ j,S (e j)=p j){j k}
    (m:g.1 (e j)=e k):p k=p j:=by rw[←h k,←m];exact(P _).trans (h j)
   have hc u o:g.1 (corEmb hn u o)=corEmb hn u o:=by
    rcases(K u (corCubHom hn g u) ⟨_,ZMod.val_lt _⟩).resolve_right (not_not.mpr fun k=>by
     simpa[S,solvedColoring,corEmb,c4_e hn,ZMod.val_add,ZMod.val_natCast,
      Nat.mod_add_mod,Nat.mod_eq_of_lt k.2]using
      (congrArg S ((corTw_spec hn g).2 u k.1).symm).trans (P _))with⟨x,y⟩
    rw[(corTw_spec hn g).2,←x,←ZMod.natCast_zmod_val (corTw hn g u),
     show(corTw hn g u).val=0 from congrArg Fin.val y];simp
   have hm o u b:g.1 (midEmb hn o u b)=midEmb hn o u b:=by
    let t:=midFl hn o g u
    rcases((M u _ t (by cases t<;>simp)).resolve_right
     (not_not.mpr fun d _=>by simpa[S,solvedColoring,midEmb,c4_e hn]using
      (congrArg S ((midFl_spec hn o g).2 u d).symm).trans (P _)))with⟨x,y⟩
    dsimp only[t]at y;rw[(midFl_spec hn o g).2,←x,Bool.eq_false_iff.mpr y,Bool.xor_false]
   have F{t o r s a b}j:S (symOrbEmb hn t o r s a b j)=_:=c4_e hn _ (symOrb t j)
   have hw r (l:1≤r.1):symOrbHom hn 1 (by simp) r r l (by simp) g=1:=
    Equiv.ext fun i=>(W _ i).resolve_right<|not_not.mpr
     ⟨Q F (symOrbHom_apply hn 1 (by simp) r r l (by simp) g i),by
      have e:=(congrArg (faceColor n) (wingSwap_comm_rubik hn r l g.2 i).symm).trans (P _)
      dsimp only[S,solvedColoring]at e;rwa[symOrbHom_apply,c4_w,c4_w,c4_e hn,c4_e hn]at e⟩
   exact⟨⟨hc,hm,hw⟩,fun q i=>by
    let f{t o r s a b}:=Q F (symOrbHom_apply hn t o r s a b g i)
    dsimp only[centProj,centCol];simp only[Fin.ext_iff.symm]
    split_ifs;exacts[f,Q (O _ _ _ _) (oblNegHom_apply ..),f,f]⟩
 · have R (h:g.1 st=st):S (g.1 st)=S st:=congrArg S h
   have J (q:_×Fin _×Fin _) m{e:Fin 24->_}{p}(c:∀ j,S (e j)=p j)
    (d:centCol (q.1,q.2.1.1,q.2.2.1)=p){i}
    (a:e ((centProj hn ⟨g,hg⟩ ⟨q,m⟩).1 i)=g.1 (e i)) (w:st.1=(e i).1) :
    S (g.1 st)=S st:=by rw[Subtype.ext w,←a,c,←d,L ⟨q,m⟩,d,c]
   have T (t:Fin 4) o r l s w (f:t≠0->s=r) (m:(if t=0 then(0,r,s)else
     (2,r,if t=2 then r else D))∈centIdxFinset n){i:Fin 24}
     (h:st.1=(symOrbEmb hn t o r s l w i).1) (k:t≠1:=by simp):=
    J _ m (e:=symOrbEmb hn t o r s l w) (fun _=>c4_e hn _ _)
     (by ext;fin_cases t<;>[rfl;exact(k rfl).elim;simp[centCol];
      simp[centCol,D,show 0≠r.1 by omega]])
     (by fin_cases t<;>[simp[centProj,symOrbHom_apply];exact(k rfl).elim;
      (rcases f (by simp)with rfl;simp[centProj,symOrbHom_apply]);
      (rcases f (by simp)with rfl;simp[centProj,show D≠s from
       Fin.ne_of_val_ne (by dsimp[D];omega),symOrbHom_apply])]) h
   obtain⟨⟨a,z,N,K⟩,_,mk⟩:=mem_image.mp st.2;let E m (b:Bool) (u:Fin 5):=embVal n m (covToZ b u)
   let f:=covPt a z;have V m{b c u v}(p:sliceCoord n N.1=E m b u) (q:sliceCoord n K.1=E m c v) :
     st.1=z0 m (f b c u v):=by
    ext i;rw[←mk];fin_cases a<;>fin_cases i<;>
     simp only[mkStickerPoint,f,covPt,z0,embSymPt,p,q,E]<;>cases z<;>norm_num[covToZ,embVal]
   have U (k:Fin n):(2*k.1+1=n∧Odd n∧∀ m,sliceCoord n k.1=E m false 0)∨
     (∃ s,∀ m,sliceCoord n k.1=E m s 3)∨∃ r:Fin (n/2),1≤r.1∧∃ s,∀ t (b:Bool),sliceCoord n k.1=
       E (mkShMap hn (if b then r else t) (if b then t else r)) s (if b then 2 else 1):=
    if m:2*k.1+1=n then .inl ⟨m,⟨k.1,by omega⟩,fun _=>by simp[sliceCoord,E,embVal,covToZ];omega⟩
    else let⟨r,s,e⟩:=depthSlice_surj k m;e▸if h:r.1=0 then
     .inr (.inl ⟨s,fun _=>by cases s<;>simp[sliceCoord_depthSlice,depthVal,h,E,embVal,covToZ]⟩)
    else .inr (.inr ⟨r,by omega,s,fun _ b=>by
     cases b<;>cases s<;>simp[sliceCoord_depthSlice,E,embVal,mkShMap,covToZ]⟩)
   have Z:=stickerCover_spec a z;have A o{b c u v}(p:st.1=z0 (fun _=>D) (f b c u v)) (h:=by simp):=
    let⟨x,y,e⟩:=(Z b c u v).2.1 h;R<|by
     rw[show st=midEmb hn o x y from Subtype.ext (p.trans (congrArg _ e))];exact hg.2.1 o x y
   have B o r l{b c u v}(p:_=z0 _ (f b c u v)) (h:=by simp):=
    let⟨_,e⟩:=(Z b c u v).2.2.2.2.1 h
    T 3 (fun _=>o) r l r (by simp) (fun _=>rfl) (by simp[centIdxFinset,l,D,Nat.odd_iff.mp o])
     (p.trans (congrArg _ e))
   have G r l{b c u v}(p:_=z0 (mkShMap hn r r) (f b c u v))
    (h:=by simp):=R<|((Z b c u v).2.2.1 h).elim (fun⟨i,e⟩=>by
    rw[show st=symOrbEmb hn 1 (by simp) r r l (by simp) i from Subtype.ext (p.trans (congrArg _ e)),
     symOrbHom_apply,hg.2.2 r l];rfl) fun⟨i,e⟩=>Subtype.ext<|by
    have u:=p.trans ((congrArg _ e).trans (c4_w hn r l i).symm)
    exact((congrArg (fun x=>(g.1 x).1) (Subtype.ext u)).trans
     (wingSwap_comm_rubik hn r l g.2 i)).trans
     (by rw[symOrbHom_apply,hg.2.2 r l];exact u.symm)
   have I (r s:Fin (n/2)) l (w:r.1<s.1){b c u v}(p:_=z0 _ (f b c u v))
    (h:=by simp):=((Z b c u v).2.2.2.2.2 h).elim
     (fun⟨_,e⟩=>T 0 (by simp) r l s (fun _=>w) (by simp)
      (mem_filter.mpr ⟨mem_univ _,l,.inl ⟨rfl,w⟩⟩) (p.trans (congrArg _ e))) fun⟨i,e⟩=>
      J (1,r,s) (mem_filter.mpr ⟨mem_univ _,l,.inr (.inl ⟨rfl,w⟩)⟩) (O r s l w) rfl
       (by simp[centProj,oblNegHom_apply])
       (p.trans ((congrArg _ e).trans (embSymPt_rhoZ n _ (symOrb 0 i)).symm))
   rcases U N with⟨_,o,u⟩|⟨x,u⟩|⟨r,X,x,u⟩<;>rcases U K with⟨_,w,v⟩|⟨y,v⟩|⟨s,Y,y,v⟩
   · rcases o with⟨d,rfl⟩;exact R<|by
      let c:Fin (2*d+1):=⟨d,by omega⟩;have p:N=c:=Fin.ext (show N.1=d by omega)
      have q:K=c:=Fin.ext (show K.1=d by omega)
      rw[show st=⟨mkStickerPoint _ (a,z,c,c),mem_image_of_mem _ (mem_univ _)⟩from
       Subtype.ext (by rw[←mk,p,q])]
      exact rubik_fixes_faceCenter d g.2 a z
   · exact A o (V _ (u _) (v _))
   · exact B o s Y (V _ (u _) (v _ true))
   · exact A w (V _ (u _) (v _))
   · rcases(Z x y 3 3).1 ⟨rfl,rfl⟩with⟨c,o,e⟩;exact R<|by
      rw[show st=corEmb hn c o.1 from Subtype.ext<|(V _ (u _) (v _)).trans<|
       (congrArg _ e).trans<|congrArg (z0 _<|corSymPt c ·)
        (Fin.ext (Nat.mod_eq_of_lt o.2).symm)];exact hg.1 c _
   · exact G s Y (V _ (u _) (v _ true))
   · exact B w r X (V _ (u _ true) (v _))
   · exact G r X (V _ (u _ true) (v _))
   · rcases lt_trichotomy r.1 s.1 with h|h|h
     · exact I r s X h (V _ (u _ true) (v _ false))
     · cases Fin.ext h;rcases(Z x y 2 2).2.2.2.1 ⟨rfl,rfl⟩with⟨_,e⟩
       exact T 2 (by simp) r X r (by simp) (fun _=>rfl) (by simp[centIdxFinset,X])
        ((V _ (u _ true) (v _ true)).trans (congrArg _ e))
     · exact I s r Y h (V _ (u _ false) (v _ true))
/-- Exact orders of `RubikGroup n`, `AllSliceRubikGroup n`, and the indistinguishable 6-color
configuration space `ColorConfigs n` for every `n >= 2` (writing `d = n / 2`). -/
theorem rubik_group_and_color_orders (n : ℕ) (hn : 2 ≤ n) :
    (Even n →
      Nat.card (RubikGroup n) =
        Nat.factorial 8 * 3 ^ 7 * (Nat.factorial 24) ^ (n / 2 - 1) *
          (Nat.factorial 24 / 2) ^ ((n / 2 - 1) ^ 2) ∧
      Nat.card (AllSliceRubikGroup n) = Nat.card (RubikGroup n) ∧
      Nat.card (ColorConfigs n) =
        Nat.factorial 8 * 3 ^ 7 * (Nat.factorial 24) ^ (n / 2 - 1) *
          (Nat.factorial 24 / (Nat.factorial 4) ^ 6) ^ ((n / 2 - 1) ^ 2)) ∧
    (Odd n →
      Nat.card (RubikGroup n) =
        Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 10 *
          (Nat.factorial 24) ^ (n / 2 - 1) *
          (Nat.factorial 24 / 2) ^ ((n / 2) * (n / 2 - 1)) ∧
      Nat.card (AllSliceRubikGroup n) = 24 * Nat.card (RubikGroup n) ∧
      Nat.card (ColorConfigs n) =
        Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 10 *
          (Nat.factorial 24) ^ (n / 2 - 1) *
          (Nat.factorial 24 / (Nat.factorial 4) ^ 6) ^ ((n / 2) * (n / 2 - 1))) := by
 classical
 open Finset Equiv Fintype Set Nat in
 let b:=RubikGroup n;let d:=ColorConfigs n;let j:=centIdxFinset n;have G:=(rubik_chain_main hn).1
 have A:=toFinite (SetLike.coe b);have C:=toFinite d
 let S:=solvedColoring n;let K:=A.toFinset.filter (colorStep n S ·=S)
 have M:Nat.card b=Nat.card d*K.card:=by
  change Nat.card (SetLike.coe b)=_
  rw[natCard_finite_eq A,natCard_finite_eq C,card_eq_sum_card_fiberwise
   (s:=A.toFinset) (f:=colorStep n S) (t:=C.toFinset) fun g h=>C.mem_toFinset.mpr
    ⟨g,A.mem_toFinset.mp h,rfl⟩,Finset.sum_congr rfl fun _ h=>show _=K.card by
   rcases C.mem_toFinset.mp h with⟨x,m,rfl⟩;exact card_equiv (Equiv.mulRight x⁻¹) fun g=>by
    simp only[mem_filter,K,coe_mulRight]
    exact and_congr (by simp[b,mul_mem_cancel_right (inv_mem m)])
     ⟨fun f=>funext fun u=>by simpa[colorStep]using congrFun f (x⁻¹ u),
      fun f=>funext fun u=>by simpa[colorStep]using congrFun f (x u)⟩,sum_const,smul_eq_mul]
 let L (q:j):=centCol (q.1.1,q.1.2.1.1,q.1.2.2.1);have H:K.card=(24^6/2)^j.card:=by
  let e:=Equiv.ofBijective (centProj hn) (centProj_bij hn)
  let P q (s:Perm (Fin 24)):=isOddPerm s=false∧∀ i,L q (s i)=L q i
  let z (f:∀ q,{s // P q s}) q:alternatingGroup (Fin 24):=
   ⟨(f q).1,(mem_alt_iff_isOdd_false _).mpr (f q).2.1⟩
  have:Fintype.card K=Fintype.card (∀ q,{s // P q s}):=card_congr
   ⟨fun g q=>let m:=mem_filter.mp g.2;let h:=(colorStab_iff hn ⟨g.1,A.mem_toFinset.mp m.1⟩).mp m.2
    ⟨(e ⟨_,h.1⟩ q).1,(mem_alt_iff_isOdd_false _).mp (e _ q).2,h.2 q⟩,
    fun f=>let x:=e.symm (z f)
    ⟨x.1.1,mem_filter.mpr ⟨A.mem_toFinset.mpr x.1.2,(colorStab_iff hn x.1).mpr
     ⟨x.2,fun q i=>by change L q ((e x q).1 i)=_;simpa[x,z]using (f q).2.2 i⟩⟩⟩,
    fun _=>Subtype.ext (congrArg (·.1.1) (e.symm_apply_apply _)),
    fun f=>funext fun q=>Subtype.ext (congrArg (·.1) (congrFun (e.apply_symm_apply (z f)) q))⟩
  rwa[card_coe,Fintype.card_pi,prod_congr rfl fun q _=>(Fintype.card_subtype _).trans
   (by convert card_color_match_parity (centCol_four _) (centCol_four _) false),
   prod_const,Finset.card_univ,card_coe]at this
 let k:=factorial 24
 have F a e (g:Nat.card b=a*(k/2)^e) (c:j.card=e):_∧Nat.card d=a*(k/factorial 4^6)^e:=
  ⟨g,eq_of_mul_eq_mul_right (Nat.pow_pos (show 0<24^6/2 by omega))<|by
   rw[mul_assoc,←mul_pow,show k/factorial 4^6*(24^6/2)=k/2 by norm_num[k,factorial],←g,M,H,c]⟩
 have D:=c4_i hn;exact⟨fun e=>let u:=F _ _ (by simpa[e]using G) (by simpa[e]using D)
  ⟨u.1,congrArg (Nat.card<|Subgroup.closure ·) (even_allSlice_eq n e).1,u.2⟩,
  fun o=>have e:=not_even_iff_odd.mpr o;let u:=F _ _ (by simpa[e]using G) (by simpa[e]using D)
  ⟨u.1,let⟨_,r⟩:=o;r▸(odd_allSlice_decomp (by omega)).2.2.2,u.2⟩⟩
private lemma card_rubik_color_ge_two {n : ℕ} (hn : 2 ≤ n) :
 2 ≤ Nat.card (RubikGroup n) ∧ 2 ≤ Nat.card (AllSliceRubikGroup n) ∧
 2 ≤ Nat.card (ColorConfigs n) := by
 open Nat in
 have f{a b c d}(p:2≤a:=by norm_num[factorial]) (q:0<c:=by norm_num[factorial]) :
   2≤a*factorial 24^b*c^d:=p.trans<|(Nat.le_mul_of_pos_right _
  (Nat.pow_pos (factorial_pos 24))).trans<|Nat.le_mul_of_pos_right _ (Nat.pow_pos q)
 have r:=rubik_group_and_color_orders n hn
 rcases even_or_odd n with h|h<;>[rcases r.1 h with⟨a,b,c⟩;rcases r.2 h with⟨a,b,c⟩]<;>
  exact⟨a▸f,b▸by first|exact a▸f |
   exact(a▸f).trans (Nat.le_mul_of_pos_left _ (by omega)),c▸f⟩
/-- Surface-area-law quadratic thermodynamic entropy limits of `RubikGroup n`,
`AllSliceRubikGroup n`, and `ColorConfigs n` as `n -> infinity`. -/
theorem thermodynamic_entropy_area_law :
    Filter.Tendsto (fun n : ℕ => Real.log (Nat.card (RubikGroup n) : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds ((4 : ℝ)⁻¹ * Real.log ((Nat.factorial 24 / 2 : ℕ) : ℝ))) ∧
    Filter.Tendsto (fun n : ℕ => Real.log (Nat.card (AllSliceRubikGroup n) : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds ((4 : ℝ)⁻¹ * Real.log ((Nat.factorial 24 / 2 : ℕ) : ℝ))) ∧
    Filter.Tendsto (fun n : ℕ => Real.log (Nat.card (ColorConfigs n) : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop
      (nhds ((4 : ℝ)⁻¹ * Real.log ((Nat.factorial 24 / (Nat.factorial 4) ^ 6 : ℕ) : ℝ))) := by
 open Filter Real in
 let Z:=Nat.factorial;let F:=Z 24;let C:=Z 8*3^7*Z 12*2^10;let B:=24*C*F
 have Q:0<B:=by dsimp[B,C,F];positivity
 have I:=tendsto_inv_atTop_zero.comp (f:=fun n:ℕ=>(n:ℝ)) tendsto_natCast_atTop_atTop
 have K (M:ℕ) (f:ℕ->ℕ) (H:0<M) (G:∀ n,4≤n->M^((n/2-1)^2)≤f n∧f n≤B^(n/2)*M^((n/2)^2)) :
   Tendsto (fun n=>log (f n)/(n:ℝ)^2) atTop (nhds ((4:ℝ)⁻¹*log M)):=
  have L:=log_nonneg (Nat.one_le_cast.mpr H);have J:=log_nonneg (Nat.one_le_cast.mpr Q)
  have E{P:ℕ->Prop}(h:∀ n:ℕ,4≤n->(4:ℝ)≤n->0<M^((n/2-1)^2)->P n):=
   eventually_atTop.mpr ⟨4,fun n d=>h n d (by exact_mod_cast d) (Nat.pow_pos H)⟩
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
   (by simpa using tendsto_const_nhds.sub (I.const_mul (2*log M)))
   (by simpa using tendsto_const_nhds.add (I.const_mul (log B))) (E fun n d _ U=>by
    have h:=log_le_log (Nat.cast_pos.mpr U) (Nat.cast_le.mpr (G n d).1)
    have:(n:ℝ)≤2*(n/2-1:ℕ)+3:=by exact_mod_cast show n≤_+3 by omega
    rw[le_div_iff₀ (by positivity),show((4:ℝ)⁻¹*log M-2*log M*(n:ℝ)⁻¹)*n^2=
     (n^2-8*n)*log M/4 by field_simp;ring1];rw[Nat.cast_pow,log_pow]at h;push_cast at h
    nlinarith[mul_nonneg (by nlinarith:(0:ℝ)≤4*(n/2-1:ℕ)^2-(n-3)^2) L,
     mul_nonneg (by linarith:(0:ℝ)≤n) L])
   (E fun n d _ U=>by
    have h:=log_le_log (Nat.cast_pos.mpr (U.trans_le (G n d).1)) (Nat.cast_le.mpr (G n d).2)
    have:2*((n/2:ℕ):ℝ)≤n:=by exact_mod_cast Nat.mul_div_le n 2
    have:(0:ℝ)≤(n/2:ℕ):=Nat.cast_nonneg _
    push_cast at h;rw[log_mul (by positivity) (by positivity),log_pow,log_pow]at h;push_cast at h
    rw[div_le_iff₀ (by positivity),show((4:ℝ)⁻¹*log M+log B*(n:ℝ)⁻¹)*n^2=
     n^2*log M/4+n*log B by field_simp]
    nlinarith[mul_nonneg (by nlinarith:(0:ℝ)≤n^2-4*(n/2:ℕ)^2) L,
     mul_nonneg (by linarith:(0:ℝ)≤n-(n/2:ℕ)) J])
 have D{a M n e}(H:0<M) (_:4≤n) (X:(n/2-1)^2≤e:=by
    simpa only[sq]using Nat.mul_le_mul (by omega) le_rfl)
   (Y:e≤(n/2)^2:=by simpa only[sq]using Nat.mul_le_mul (by omega) (by omega))
   (A:a≤24*C:=by norm_num[Z,C]) (_:0<a:=by positivity) :
   M^((n/2-1)^2)≤a*F^(n/2-1)*M^e∧a*F^(n/2-1)*M^e≤B^(n/2)*M^((n/2)^2):=
  ⟨(Nat.pow_le_pow_right H X).trans (Nat.le_mul_of_pos_left _ (by dsimp[F];positivity)),by
   rw[show B^(n/2)=B*B^(n/2-1)by cases k:n/2<;>[omega;simp[pow_succ']]]
   exact Nat.mul_le_mul (Nat.mul_le_mul (A.trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos 24)))
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by dsimp[C];positivity)) _))
    (Nat.pow_le_pow_right H Y)⟩
 have p:0<F/2∧0<F/Z 4^6:=by norm_num[Z,F]
 refine⟨K _ _ p.1 ?_,K _ _ p.1 ?_,K _ _ p.2 ?_⟩<;>intro n h<;>(
  have r:=rubik_group_and_color_orders n (by omega);rcases Nat.even_or_odd n with e|o<;>
   [rcases r.1 e with⟨a,b,c⟩;rcases r.2 o with⟨a,b,c⟩]<;>
   simp only[b,a,c,←mul_assoc]<;>exact D (by first|exact p.1|exact p.2) h)
private lemma c4_l {a b : Fin 12} : locAxis a=locAxis b->locSide a=locSide b->
 ((if locIsInv a then 3 else 1)=if locIsInv b then 3 else 1)->a=b := by
 intro p q r;fin_cases a<;>fin_cases b<;>simp[locAxis,locSide,locIsInv]at p q r ⊢
private lemma c4_j {n : ℕ} {ι} [Fintype ι] : ∀{a:Finset _}(b) (f:_->ℝ) (m:ι->_),
 Function.Injective m->(∀ i, m i∈a)->∑ i, edgeSqSum n b f (m i)≤∑ s∈a, edgeSqSum n b f s := by
 classical
 open Finset in
 intro a b f m hi hm;rw[←sum_image fun _ _ _ _ h=>hi h]
 exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun i _=>hm i) fun _ _ _=>
  sum_nonneg fun _ _=>sq_nonneg _
private lemma qtm_le_unnorm_dir {n : ℕ} (hn : 2 ≤ n) {S : Set (Equiv.Perm (Sticker n))} (hSf :
 S.Finite) (hsub : sliceQuarterGens n ⊆ S) {Gf : Finset (Equiv.Perm (Sticker n))} (f : Equiv.Perm
 (Sticker n) → ℝ) : qtmUnnormDir n Gf f ≤ (2 : ℝ)⁻¹ * ∑ s ∈ hSf.toFinset, edgeSqSum n Gf f s := by
 let z m:=if locIsInv m then 3 else 1;have b m:1≤z m∧z m≤3:=by dsimp[z];cases locIsInv m<;>simp
 have h:=c4_j Gf f (fun p:Fin _×_=>qtmMove n p.1 p.2) (fun⟨_,x⟩ ⟨_,y⟩ e=>
   let⟨a,k,i⟩:=sliceTurn_param_inj hn (b x).1 (b x).2 (b y).1 (b y).2 e
   let⟨p,s⟩:=Prod.mk.inj (depthSlice_inj n k);Prod.ext p (c4_l a s i))
  fun p=>hSf.mem_toFinset.mpr (hsub (qtmMove_mem_sliceQuarter n p.1 p.2))
 rw[Fintype.sum_prod_type]at h;exact mul_le_mul_of_nonneg_left h (by positivity)
private lemma c4_a : ∀{n:ℕ}, 2≤n->∀ S:Set _, allSliceQuarterGens n⊆S->∀ D:Finset _,
 (∀ g, g∈D↔g∈AllSliceRubikGroup n)->∀ F:Finset _, (∀ s, s∈F↔s∈S)->∀ f:_->ℝ, (∑ g∈D, f g=0)->
 ∑ g∈D, f g^2≤276*1*((2:ℝ)⁻¹*∑ s∈F, edgeSqSum n D f s) := by
 classical
 open Finset Set Equiv Subgroup in
 intro n l S j D b F d f o;have P:=(rubik_chain_main l).2.2
 rcases Nat.even_or_odd n with e|⟨k,rfl⟩
 · rcases even_allSlice_eq n e with⟨p,q⟩
   have h g:g∈D↔g∈RubikGroup n:=(b g).trans (by simp[AllSliceRubikGroup,RubikGroup,p])
   have t:=toFinite S;have c:=qtm_le_unnorm_dir l t (q▸j) (Gf:=D) f
   rw[show t.toFinset=F from Finset.ext fun s=>t.mem_toFinset.trans (d s).symm]at c
   linarith[(P D h f).1 o]
 · let c:=cubeRot (2*k+1);let z1:=centralMove k
   let G:=RubikGroup (2*k+1);let A:=AllSliceRubikGroup (2*k+1);have H:1≤k:=by omega
   have T:=toFinite (SetLike.coe G);have U:=toFinite (SetLike.coe A)
   obtain⟨K,eG⟩:∃ x,x=T.toFinset:=⟨_,rfl⟩;have M g:g∈K↔g∈G:=by rw[eG];exact T.mem_toFinset
   rcases odd_allSlice_decomp H with⟨rt,ex,nm,_⟩
   have L:G≤A:=closure_mono (singmasterGens_sub_allSlice _)
   have C (w:_->ℝ):∑ g∈D,w g=∑ r,∑ u∈K,w (c r*u):=by
    rw[←sum_product'];symm;exact sum_bij' (fun p _=>c p.1*p.2)
     (fun g h=>let q:=(ex g ((b g).mp h)).choose;(q.1,q.2.1))
     (fun p m=>(b _).mpr (mul_mem (rt p.1) (L ((M _).mp (mem_product.mp m).2))))
     (fun g h=>mem_product.mpr ⟨mem_univ _,(M _).mpr (ex g ((b g).mp h)).choose.2.2⟩) (fun p m=>by
      have u:=(M _).mp (mem_product.mp m).2
      have z:=((ex _ (mul_mem (rt p.1) (L u))).choose_spec.2 (p.1,⟨p.2,u⟩) rfl).symm
      exact Prod.ext (congrArg (·.1) z) (congrArg (·.2.1) z))
     (fun g h=>(ex g ((b g).mp h)).choose_spec.1.symm) fun _ _=>rfl
   let I:=U.fintype;let J:=T.fintype;let B:= @subgAvg _ _ G J f
   let z2:= @subgAvg_right_inv _ _ G J f
   have X : @Set.toFinset _ (A:Set _) I=D:=Finset.ext fun g=>(@Set.mem_toFinset _ _ I g).trans
    (b g).symm;have Y : @Set.toFinset _ (G:Set _) J=K:=Finset.ext fun g=>
    (@Set.mem_toFinset _ _ J g).trans (M g).symm
   rcases @subgAvg_orth_split _ _ A G I J L f with⟨O,N,Z⟩;rw[X]at O N
   have:2≤Nat.card G:=(card_rubik_color_ge_two l).1
   have Q:∑ g∈D,(f g-B g)^2≤276*qtmUnnormDir _ D f:=by
    rw[C];refine(sum_le_sum (g:=fun r=>276*qtmUnnormDir _ K fun u=>
     f (c r*u)) fun r _=> ?_).trans (le_of_eq ?_)
    · let w u:=f (c r*u)
      have e u (h:u∈K):w u-B (c r*u)=w u-B (c r):=congrArg (_-·) (z2 _ ((M _).mp h))
      have z:=Z (c r);rw[subgAvg,Y,sum_congr rfl e,mul_eq_zero]at z
      have g:=(P K M fun u=>w u-B (c r)).1
       (z.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))))
      rwa[←sum_congr rfl fun u m=>congrArg (·^2) (e u m),
       show qtmUnnormDir _ K _=qtmUnnormDir _ K w by
        simp only[qtmUnnormDir,edgeSqSum,sub_sub_sub_cancel_right]]at g
    · simp only[qtmUnnormDir,edgeSqSum,←mul_sum,C,mul_assoc];congr 2
      rw[sum_comm];exact sum_congr rfl fun _ _=>sum_comm
   let R:Fin ((2*k+1)/2)×Fin 12 ⊕ Fin 6->Fin 3×Fin (2*k+1)×ℕ:=fun
    | .inl (r,m)=>(locAxis m,depthSlice _ r (locSide m),if locIsInv m then 3 else 1)
    | .inr m=>(⟨m.1/2,by omega⟩,⟨k,by omega⟩,if m.1 % 2=1 then 3 else 1)
   let E:Fin _×_ ⊕ _->_:=Sum.elim (fun p=>qtmMove _ p.1 p.2) z1
   have V x:E x=sliceTurn _ (R x).1 (R x).2.1^(R x).2.2∧1≤(R x).2.2∧(R x).2.2≤3:=by
    rcases x with⟨_,m⟩|m
    · exact⟨rfl,by dsimp only[R];cases locIsInv m<;>simp⟩
    · dsimp only[E,R,z1,centralMove,Sum.elim_inr];by_cases h:m.1 % 2=1<;>simp[h]
   have W:=c4_j D f E (fun x y e=>by
    let p:=V x;let q:=V y;rw[p.1,q.1]at e
    rcases sliceTurn_param_inj l p.2.1 p.2.2 q.2.1 q.2.2 e with⟨a,s,i⟩
    have sv:=congrArg Fin.val s;have:=congrArg Fin.val a
    rcases x with⟨r,u⟩|u<;>rcases y with⟨t,v⟩|v<;>dsimp only[R]at*
    · rcases Prod.mk.inj (depthSlice_inj _ s)with⟨rfl,l⟩
      exact congrArg _ (Prod.ext rfl (c4_l a l i))
    · exact(depthSlice_ne_mid _ r _ (by rw[sv])).elim
    · exact(depthSlice_ne_mid _ t _ (by rw[←sv])).elim
    · congr 1;ext;split_ifs at i<;>omega)
    (Sum.rec (fun p=>(d _).mpr<|j<|sliceQuarterGens_sub_allSliceQuarter _<|
     qtmMove_mem_sliceQuarter _ p.1 p.2) fun m=>(d _).mpr (j (centralMove_mem_allSliceQuarter k m)))
   have:=odd_allSlice_quotient_gap H b B (fun g _ _ u=>z2 g u) (N.trans o)
   have:=sum_le_sum (s:=univ) fun m _=>
    show edgeSqSum _ D B (z1 m)≤edgeSqSum _ D f (z1 m)by
     have h:= @subgAvg_dirichlet_split _ _ A G I J L
      (fun x y=>by simpa using nm x⁻¹ (inv_mem y)) _ (centralMove_mem_allSlice k m) f
     rw[X]at h;dsimp only[edgeSqSum,B];linarith[sum_nonneg (s:=D) fun g _=>
      sq_nonneg (f g-B g-(f (g*z1 m)-B (g*z1 m)))]
   rw[Fintype.sum_sum_type,Fintype.sum_prod_type]at W;unfold qtmUnnormDir at Q
   simp only[E,Sum.elim_inl,Sum.elim_inr]at W
   have:0≤∑ m,edgeSqSum _ D f (z1 m):=sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _
   linarith
private lemma all_models_lower_bounds {n : ℕ} (hn : 2 ≤ n) : let d := n / 2
 1 / (4968 * (d : ℝ)) ≤ spectralGap n ∧ 1 / (3312 * (d : ℝ)) ≤ cayleySpectralGap n (RubikGroup n)
 (sliceQuarterGens n) ∧ 1 / (9936 * (n : ℝ)) ≤ cayleySpectralGap n (RubikGroup n) (wideGens n) ∧
 1 / (6624 * (n : ℝ)) ≤ cayleySpectralGap n (RubikGroup n) (wideQuarterGens n) ∧ 1 / (2484 *
 (n : ℝ)) ≤ cayleySpectralGap n (AllSliceRubikGroup n) (allSliceGens n) ∧ 1 / (1656 * (n : ℝ)) ≤
 cayleySpectralGap n (AllSliceRubikGroup n) (allSliceQuarterGens n) := by
 classical
 open Finset Set Equiv in
 intro d; let Y := RubikGroup n; have D:1≤d := by omega
 have P := (rubik_chain_main hn).2.2; have Q := card_rubik_color_ge_two hn
 have N X f s:0≤edgeSqSum n X f s := sum_nonneg fun _ _=>sq_nonneg _
 let Z m := if locIsInv m then 3 else 1
 have K m:(Z m=1∨Z m=3)∧1≤Z m∧Z m≤3 := by dsimp[Z]; cases locIsInv m<;>simp
 let e m := wideTurn n (locAxis m) (locSide m)
 let z1 X (b:Finset _) f := (2:ℝ)⁻¹*∑ s∈b, edgeSqSum n X f s
 have W S (z:wideQuarterGens n⊆S) X (j:∀ g, g∈X↔g∈Y) b (k:∀ s, s∈b↔s∈S) f :
   qtmUnnormDir n X f≤4*z1 X b f := by
  let M (r:Fin d) m := e m (r.1+1)^Z m; have V r m:M r m∈wideQuarterGens n:=
   ⟨_, _, r.1+1, Z m, _, by omega, by omega, (K m).1,
    isWideTurn_wideTurn n _ _ _, rfl⟩
  have U r m:M r m∈RubikGroup n:=
   (singmaster_generators_and_group_coincidence n hn).2.2.2.2.2.2.2.2.2.1 ▸
    Subgroup.subset_closure (V r m)
  let C:Perm (Fin d) := ⟨fun r=>⟨if r.1=0 then d-1 else r.1-1, by have := r.2; split_ifs<;>omega⟩,
    fun r=>⟨if r.1+1=d then 0 else r.1+1, by have := r.2; split_ifs<;>omega⟩,
    fun r=>Fin.ext (by have := r.2; dsimp; split_ifs<;>omega),
    fun r=>Fin.ext (by have := r.2; by_cases h:r.1+1=d<;>simp[h]; omega)⟩
  let z2 := edgeSqSum n X f; have u := sum_le_sum (s := univ) fun r _=>sum_le_sum (s := univ) fun m
  _=>
   show z2 (qtmMove n r m)≤2*(z2 (M r m)+z2 (M (C r) m))by
    by_cases h:r.1=0
    · rw[show qtmMove n r m=M r m by simp only[qtmMove, M, e, Z,
       wideTurn_one n _ _ D, show r=⟨0, D⟩from Fin.ext h]]
      linarith[N X f (M r m), N X f (M (C r) m)]
    · have A:Commute (e m (r.1+1)) (e m r.1)⁻¹ := Commute.inv_right (condAxisPerm_comm n ..)
      have R := edgeSqSum_word_le n j f [M r m, (M (C r) m)⁻¹] fun _ x=>by
       rcases List.mem_cons.mp x with rfl|x;· exact U r m
       rw[List.mem_singleton.mp x]; exact inv_mem (U _ m)
      rw[show qtmMove n r m=M r m*(M (C r) m)⁻¹ by
       dsimp[qtmMove, M, e, C]; rw[if_neg h, Nat.sub_add_cancel (by omega),
        sliceTurn_eq_wideTurn_mul_inv, A.mul_pow, inv_pow]]
      simpa[edgeSqSum_inv n j f (U (C r) m)]using R
  simp_rw[←mul_sum, sum_add_distrib]at u; rw[Equiv.sum_comp C fun r=>∑ m, z2 (M r m)]at u
  have w := c4_j X f (fun p:Fin d×Fin 12=>M p.1 p.2) (fun⟨u, x⟩ ⟨v, y⟩ e=>by
    rcases wideTurn_param_inj hn (by omega) (by have := u.2; omega) (by omega)
     (by have := v.2; omega) (K x).2.1 (K x).2.2 (K y).2.1 (K y).2.2 e with⟨a, s, _, i⟩
    exact Prod.ext (Fin.ext (by omega)) (c4_l a s i))
   fun p=>(k _).mpr (z (V p.1 p.2))
  rw[Fintype.sum_prod_type]at w; dsimp only[z1, z2]at u ⊢;unfold qtmUnnormDir; linarith
 have T S (z:sliceQuarterGens n⊆S) X (_:∀ g, g∈X↔g∈Y)
   b (k:∀ s, s∈b↔s∈S) f : qtmUnnormDir n X f≤1*z1 X b f := by
  have t := toFinite S
  rw[one_mul, ←show t.toFinset=b from Finset.ext fun s=>t.mem_toFinset.trans (k s).symm]
  exact qtm_le_unnorm_dir hn t z (Gf := X) f
 have:(0:ℝ)<(n/2:ℕ)∧2*((n/2:ℕ):ℝ)≤n := ⟨Nat.cast_pos.mpr D, by exact_mod_cast Nat.mul_div_le n 2⟩
 have J{H:Subgroup _}{S:Set _}{B}{g:ℝ}{c:ℕ}(hH:2≤Nat.card H)
   (q:Nat.card S=c) (u:∀ X, (∀ x, x∈X↔x∈H)->∀ b, (∀ s, s∈b↔s∈S)->∀ f, (∑ x∈X, f x=0) ->
    ∑ x∈X, f x^2≤276*g*z1 X b f)
   (F:276*g*c≤B := by push_cast; linarith) (o:0<c := by omega) (G:0<g := by norm_num) :
   1/B≤cayleySpectralGap n H S := by
  have E:0<276*g*c := mul_pos (by positivity) (Nat.cast_pos.mpr o)
  let I := (toFinite (SetLike.coe H)).fintype; let O := (toFinite S).fintype
  exact le_trans (by rw[div_div, q, one_div_le_one_div (E.trans_le F) E]; exact F)
   (@cayleySpectralGap_ge_of_unnorm n H I S O hH (q▸o) _ fun f l=>by
    rw[div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm _ (276*g)]
    exact u _ (fun _=> @Set.mem_toFinset _ _ I _) _ (fun _=> @Set.mem_toFinset _ _ O _) f l)
 have L{S g B}{c:ℕ}q (u:∀ X, (∀ x, x∈X↔x∈Y)->∀ b, (∀ s, s∈b↔s∈S)->∀ f, qtmUnnormDir n X f≤g*z1 X b
 f)
   (F:276*g*c≤B := by push_cast; linarith) (o:0<c := by omega) (G:0<g := by norm_num):=
  J Q.1 (S := S) q (fun X j b k f l=>by
   linarith[(P X j f).1 l, mul_le_mul_of_nonneg_left (u X j b k f)
    (show(0:ℝ)≤276 by norm_num)]) F o G
 rcases gen_set_irrefl_symm_card hn with⟨a, p, r, s, t, v⟩
 exact⟨L a.2.2 (T _ (sliceQuarterGens_sub_singmaster n)), L p.2.2 (T _ Subset.rfl),
  L r.2.2 (W _ (wideQuarterGens_sub_wide n)), L s.2.2 (W _ Subset.rfl),
  J Q.2.1 t.2.2 (c4_a hn _ (allSliceQuarterGens_sub_allSlice n)),
  J Q.2.1 v.2.2 (c4_a hn _ Subset.rfl)⟩
private def orb24Pt (kind : Fin 4) (i : Fin 24) : ℤ × ℤ × ℤ := match kind with
 | 0 => corSymPt ⟨i.1 / 3, by omega⟩ ⟨i.1 % 3, by omega⟩
 | 1 => midSymPt ⟨i.1 / 2, by omega⟩ (i.1 % 2 == 1) | 2 => symOrb 2 i | 3 => symOrb 3 i
private def eigVec (dip : Fin 3) (p : ℤ × ℤ × ℤ) : ℤ := let c := symFacePt p; match dip with
 | 0 => if c.1 < 2 then 2 else -1 | 1 => if c = 1 then 1 else if c = 0 then -1 else 0
 | 2 => if |p.2.2| = 4 then -1 else if p.2.2 = 0 then 0 else 1
private def symActPow (a : Fin 3) (e : ℕ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := match e with
 | 0 => p | m + 1 => symAxisRot a false (symActPow a m p)
private def upperEigCheck : Bool :=
 let chk (kind : Fin 4) (dip : Fin 3) (exps : List ℕ) (mags : List (List ℤ)) (gam : ℤ) : Bool :=
  (((List.finRange 24).map fun i => eigVec dip (orb24Pt kind i)).sum == 0) && (((List.finRange
   24).map fun i => if symFacePt (orb24Pt kind i) == 0 then eigVec dip (orb24Pt kind i) else 0).sum
   != 0) &&
  ((List.finRange 24).all fun j => let pj := orb24Pt kind j
   let s : ℤ := (mags.map fun ms => ((List.finRange 3).map fun a => ([false, true].map fun sd =>
    let sg : ℤ := if sd then 1 else -1
    (exps.map fun e =>
     let q := if ms.any (fun m => symCoord a pj == sg * m) then symActPow a (4 - e) pj else pj
     eigVec dip pj - eigVec dip q).sum).sum).sum).sum
   s == gam * eigVec dip pj)
 chk 0 0 [1, 2, 3] [[3, 4]] 6 && chk 0 1 [1, 3] [[3, 4]] 4 && chk 1 2 [1, 2, 3] [[3, 4]] 2 && chk 1
 2 [1, 3] [[3, 4]] 2 && chk 2 0 [1, 2, 3] [[2, 3, 4]] 6 && chk 2 1 [1, 3] [[2, 3, 4]] 4 && chk 3 1
 [1, 2, 3] [[2, 3, 4]] 4 && chk 3 1 [1, 3] [[2, 3, 4]] 2
private lemma upperEigCheck_true : upperEigCheck = true := rfl
private lemma orb24Pt_bounds (kind : Fin 4) (i : Fin 24) :
 |((orb24Pt kind i).1)| ≤ 4 ∧ |((orb24Pt kind i).2.1)| ≤ 4 ∧ |((orb24Pt kind i).2.2)| ≤ 4 := by
 open List Nat in
 have c:((finRange 4).all fun k=>(finRange 24).all fun j=>let p:=orb24Pt k j
  ble p.1.natAbs 4&&ble p.2.1.natAbs 4&&ble p.2.2.natAbs 4)=true:=rfl
 simp only[all_eq_true,mem_finRange,true_implies,Bool.and_eq_true,ble_eq]at c
 have:=c kind i;simp only[abs_le];refine⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩<;>omega
private def c4_p : List ℤ->Fin 3->Bool->ℕ->ℤ×ℤ×ℤ->ℤ×ℤ×ℤ := fun l a s d p=>
 if l.any (fun m=>symCoord a p==(if s then 1 else -1)*m)then symActPow a d p else p
private def c4_f : Fin 4->ℤ×ℤ×ℤ->Fin 24 := fun k p=>
 ((List.finRange 24).find? (orb24Pt k ·==p)).getD 0
private lemma orb24_single_step {n : ℕ} (kind : Fin 4) (dip : Fin 3) (ms : List ℤ) (a : Fin 3)
 (sd : Bool) (e : ℕ) (emb : Fin 24 → Sticker n) (s : Equiv.Perm (Sticker n)) (c : Sticker n → Fin 6)
 (hms : ms = [4] ∨ ms = [3, 4] ∨ ms = [2, 3, 4]) (he1 : 1 ≤ e) (he3 : e ≤ 3) (hs : ∀ i : Fin 24,
 s (emb i) = if ms.any (fun m => symCoord a (orb24Pt kind i) == (if sd then 1 else -1) * m) then
 ⟨axisRotPow a e (emb i).1, by
  have : ∀ m p, p ∈ stickerFinset n → axisRotPow a m p ∈ stickerFinset n := fun m => by
   induction m with
   | zero => exact fun _ h => h
   | succ m ih => exact fun p h => axisRot_mem_stickerFinset a (ih p h)
  exact this e (emb i).1 (emb i).2⟩ else emb i)
 (hsh0 : ∃ sh : Fin 3 → Fin (n / 2), ∀ i, (emb i).1 = embSymPt n sh (orb24Pt kind i)) :
 (∑ i : Fin 24, (if c (emb i) = 0 then (eigVec dip (orb24Pt kind i) : ℝ) else 0) -
  ∑ i : Fin 24, (if c (s (emb i)) = 0 then (eigVec dip (orb24Pt kind i) : ℝ) else 0)) =
 ∑ j : Fin 24, if c (emb j) = 0 then ((eigVec dip (orb24Pt kind j) - eigVec dip
 (if ms.any (fun m => symCoord a (orb24Pt kind j) == (if sd then 1 else -1) * m)
  then symActPow a (4 - e) (orb24Pt kind j) else orb24Pt kind j) : ℤ) : ℝ) else 0 := by
 open Finset Equiv List in
 let _:=hms;let _:=he1;let o:=orb24Pt kind;let P:=c4_p ms a sd;let F:=c4_f kind;let K:=symCoord a
 let L:=symActPow a;have C:((finRange 4).all fun k=>(finRange 3).all fun b=>
  (finRange 24).all fun i=>
  let q:=orb24Pt k i;let r:=symActPow b 1 q;(c4_f k q==i)&&
   (orb24Pt k (c4_f k r)==r)&&(symCoord b r==symCoord b q)&&(symActPow b 4 q==q))=true:=rfl
 simp only[all_eq_true,mem_finRange,true_implies,Bool.and_eq_true,beq_iff_eq]at C;have h:=C kind a
 have R d:∀ i,∃ j,L d (o i)=o j∧K (o j)=K (o i):=by
  induction d with|zero=>exact fun i=>⟨i,rfl,rfl⟩|succ _ f=>exact fun i=>
   let⟨j,u,v⟩:=f i;⟨_,(congrArg (symAxisRot a false) u).trans (h j).1.1.2.symm,
    by dsimp only[o,K];rw[(h j).1.1.2,(h j).1.2];exact v⟩
 have A d x y:L d (L x y)=L (d+x) y:=by
  induction d with|zero=>simp[L,symActPow]|succ _ f=>simp[L,symActPow,f,Nat.succ_add]
 have S d i:o (F (P d (o i)))=P d (o i)∧K (P d (o i))=K (o i):=by
  rcases R d i with⟨j,u,v⟩;dsimp only[P,c4_p,F,K,L,o]at u v ⊢
  split_ifs<;>simp[u,v,(h j).1.1.1,(h i).1.1.1]
 have I d (D:d≤4) i:F (P (4-d) (P d (o i)))=i:=by
  rw[show P (4-d) (P d (o i))=o i by
   have q:=(S d i).2;dsimp only[P,c4_p,K,L,o]at q A ⊢;simp only[q]
   generalize ms.any _=b;cases b<;>[rfl;simp only[ite_true,A,show 4-d+d=4 by omega,(h i).2]]]
  exact(h i).1.1.1
 let p:Perm (Fin 24):=⟨fun i=>F (P e (o i)),fun i=>F (P (4-e) (o i)),
  fun i=>by dsimp;rw[(S e i).1];exact I e (by omega) i,
  fun i=>by have:=I (4-e) (by omega) i;dsimp;rw[(S _ i).1];rwa[show 4-(4-e)=e by omega]at this⟩
 rcases hsh0 with⟨t,E⟩;let B:=embSymPt n t
 have H d q:axisRotPow a d (B q)=B (L d q):=by
  induction d with|zero=>rfl|succ _ f=>
   simp only[axisRotPow,L,symActPow,f]
   fin_cases a<;>ext j<;>fin_cases j<;>simp[axisRot,symAxisRot,B,embSymPt,embVal_neg]
 let g j:=if c (emb j)=0 then(eigVec dip (P (4-e) (o j)):ℝ)else 0
 rw[show(∑ i,if c (s (emb i))=0 then(eigVec dip (o i):ℝ)else 0)=∑ j,g j by
  rw[←Equiv.sum_comp p g];refine sum_congr rfl fun i _=> ?_
  rw[show s (emb i)=emb (p i)from Subtype.ext<|by
    rw[hs i,apply_ite Subtype.val,E (p i)];change _=B (o (F _))
    rw[(S e i).1];dsimp only[P,c4_p,o];split_ifs<;>(first|rw[E i,H]|exact E i),
   show o i=P (4-e) (o (p i))from
    (congrArg o (p.symm_apply_apply i).symm).trans (S _ (p i)).1],←sum_sub_distrib]
 exact sum_congr rfl fun j _=>by dsimp only[g,o,P,c4_p];by_cases m:c (emb j)=0<;>simp[m]
private def c4_m (n : ℕ) (w m q : Bool) : Set (Equiv.Perm (Sticker n)) :=
 if w then if q then wideQuarterGens n else wideGens n
 else if m then if q then allSliceQuarterGens n else allSliceGens n
 else if q then sliceQuarterGens n else singmasterGens n
private noncomputable def c4_F : ∀{n:ℕ}, Fin 4->Fin 3->(Fin 24->Sticker n)->(Sticker n->Fin 6)->ℝ :=
 fun k d e c=>∑ i, if c (e i)=0 then(eigVec d (orb24Pt k i):ℝ)else 0
private lemma c4_u : ∀{n:ℕ}, 2≤n->∀{H:Subgroup _}, RubikGroup n≤H->∀{k} l b T q, c4_m n b T q⊆H->
 ∀(g0:ℤ){o:_->Sticker n}{t}, (∀ i, (o i).1=embSymPt n t (orb24Pt k i))->
 (b=true->2≤n/2∧(t 1).1=n/2-1∧2≤k.1∧l≠2)->(b=false->k.1<2∧(T=true->k=0))->
 (∀ i, ∃ h∈RubikGroup n, h (o 0)=o i)->(let r := List.finRange; let p := orb24Pt k
  let v i := eigVec l (p i)
  ((((r 24).map v).sum==0)&&(((r 24).map fun i=>if symFacePt (p i)==0 then v i else 0).sum !=0)&&
  ((r 24).all fun j=>(((r 3).map fun a=>([false, true].map fun y=>((if q then [1, 3] else
  [1, 2, 3]:List ℕ).map fun u=>v j-eigVec l (c4_p (if b then [2, 3, 4] else [3, 4]) a y (4-u)
  (p j))).sum).sum).sum)==g0*v j))=true)->∀ S:Finset _, (∀ s, s∈S↔s∈c4_m n b T q)->∀ G:Finset _,
 (∀ x, x∈G↔x∈H)->let f x := c4_F k l o (colorStep n (solvedColoring n) x)
 (∑ x∈G, f x=0)∧c4_F k l o (solvedColoring n)≠0∧(2:ℝ)⁻¹*∑ s∈S, ∑ x∈G, (f x-f (x*s))^2=g0*∑ x∈G,
 f x^2 := by
 classical
 open Finset List in
 intro n hn H hG k l b T q hS g0 o t he hw ho ht hk S sS G sH f
 let z0 := solvedColoring n; let O := orb24Pt k; let z2 := sliceTurn n; let z3 := wideTurn n
 let P := depthSlice n; let F := c4_F k l o; let d := n/2; have D:1≤d := by omega
 simp only[Bool.and_eq_true, beq_iff_eq, bne_iff_ne, all_eq_true, mem_finRange, true_implies]at hk
 have U (z:Fin 24->ℤ):(∑ i, (z i:ℝ))=((finRange 24).map z).sum := by
  rw[←Fin.sum_univ_def]; push_cast; simp
 refine⟨by
  dsimp only[f, c4_F]; rw[sum_comm, sum_congr rfl (g := fun i=>(eigVec l (O i):ℝ)*
   (G.filter fun g=>z0 (g (o 0))=0).card) fun i _=>let⟨h, m, e⟩ := ht i; by
    simp only[sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm _ (eigVec .. :
    ℝ)]
    exact congrArg (_*·)<|congrArg Nat.cast<|card_equiv (Equiv.mulRight h) fun g=>by
     rw[Finset.mem_filter, Finset.mem_filter]
     exact and_congr ((sH g).trans ((mul_mem_cancel_right (hG m)).symm.trans (sH (g*h)).symm)) (by
       change z0 (g (o i))=0↔z0 (g (h _))=0; rw[e]),
  ←sum_mul, U, hk.1.1, Int.cast_zero, zero_mul], by
  unfold c4_F; rw[sum_congr rfl fun i _=>show _=((if symFacePt (O i)=0 then
   eigVec l (O i)else 0:ℤ):ℝ)by
    change (if faceColor n _=0 then _ else _)=_; rw[he i, c4_e hn]; split_ifs<;>simp[O], U]
  exact Int.cast_ne_zero.mpr hk.1.2, ?_⟩
 suffices ∀ c, ∑ s∈S, (F c-F (colorStep n c s))=g0*F c by
  rw[show G=(SetLike.coe H).toFinset by ext; simp[sH],
   dirichlet_eq_inner_of_symm H S (fun _ h=>hS ((sS _).mp h)) f, sum_comm, mul_sum,
  ←sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun g _=>by
   rw[show(S.card:ℝ)*f g^2=∑ _∈S, f g^2 by simp, ←sum_sub_distrib]; simp_rw[sq, ←mul_sub, ←mul_sum]
   rw[show ∑ s∈S, (f g-f (g*s))=_ from this _]; ring1
 intro c; let E:List ℕ := if q then[1, 3]else[1, 2, 3]; let M:List ℤ := if b then[2, 3, 4]else[3, 4]
 let I:Finset (Fin 3×Bool×ℕ) := univ ×ˢ univ ×ˢ E.toFinset
 let K (p:Fin 3×_×_) := if b then z3 p.1 p.2.1 d^p.2.2 else z2 p.1 (P ⟨0, D⟩ p.2.1)^p.2.2
 have B{e}(h:e∈E):1≤e∧e≤3 := by cases q<;>simp[E]at h<;>omega
 have A{e}:e∈E↔if q then e=1∨e=3 else 1≤e∧e≤3 := by
  cases q<;>[skip; simp[E]]; simp[E]; omega
 have Y{a j x}:IsSliceTurn n a j x↔x=z2 a j:=
  ⟨isSliceTurn_eq, by rintro rfl; exact isSliceTurn_sliceTurn n a j⟩
 have Z{a y w x}:IsWideTurn n a y w x↔x=z3 a y w:=
  ⟨isWideTurn_eq, by rintro rfl; exact isWideTurn_wideTurn n a y w⟩
 have L{s}:s∈c4_m n false T q↔∃ a j e, (T=false->2*j.1+1≠n)∧e∈E∧s=z2 a j^e := by
  cases T<;>cases q<;>simp[c4_m, singmasterGens, sliceQuarterGens, allSliceGens,
   allSliceQuarterGens, A, Y, and_assoc]
 have W{s}:s∈c4_m n true T q↔∃ a y w e, 1≤w∧w≤d∧e∈E∧s=z3 a y w^e := by
  cases q<;>simp[c4_m, wideGens, wideQuarterGens, A, Z, d, and_assoc]
 have C i a:(o i).1 a=embVal n t (symCoord a (O i)) := by rw[he i]; fin_cases a<;>rfl
 have J:(let f := finRange; (f 4).all fun u=>(f 24).all fun i=>(f 3).all fun a=>
  let p := orb24Pt u i; let z := symCoord a p
  (if u.1<2 then([-4, -3, 0, 3, 4]:List ℤ).contains z&&((z != 0)||(u==1))
   else([-4, -2, 0, 2, 4]:List ℤ).contains z)&&([(0:Fin 3), 1].all fun u=>
    [false, true].all fun y=>([1, 2, 3]:List ℕ).all fun e=>
     eigVec u p==eigVec u (c4_p [4] a y (4-e) p)))=true := rfl
 simp only[all_eq_true, mem_finRange, true_implies, Bool.and_eq_true]at J
 have V (g:b=true) a s w (p:1≤w) (x:w≤d) i:inWideBlock n a s w (o i).1=
   ((if w=d then[2, 3, 4]else[4]:List ℤ).any fun m=>
    symCoord a (O i)==(if s then 1 else -1)*m) := by
  have z := (J k i a).1; have u := (hw g).2.1
  have:2≤d∧2*d≤n∧n≤2*d+1 := ⟨(hw g).1, by omega, by omega⟩
  simp only[show ¬k.1<2 by have := (hw g).2.2.1; omega, ite_false, contains_iff_mem,
   List.mem_cons, not_mem_nil, or_false]at z
  rw[Bool.eq_iff_iff, inWideBlock_iff]; refine⟨fun⟨j, p, x⟩=>by
    have := j.2; rw[inSliceLayer, C]at x; dsimp only[embVal, sliceCoord]at x
    rw[u]at x; dsimp only[depthVal]at x; rcases z with r|r|r|r|r<;>(rw[r]at x ⊢;by_cases e:w=d<;>
     [rw[if_pos e]; rw[if_neg e]]<;>cases s<;>simp at p x ⊢<;>omega),
   fun h=>⟨P ⟨if symCoord a (O i)=(if s then 4 else -4)then 0 else d-1,
    by split_ifs<;>omega⟩ s, by
     refine⟨?_, ?_⟩<;>[dsimp only[P, depthSlice];
      (dsimp only[P]; rw[inSliceLayer_depthSlice, C]; dsimp only[embVal]
       rw[u]; dsimp only[depthVal])]<;>
     (by_cases e:w=d<;>[simp only[e, ite_true]at h ⊢;rw[if_neg e]at h]<;>
      rcases z with r|r|r|r|r<;>(rw[r]at h ⊢;cases s<;>simp at h ⊢<;>omega))⟩⟩
 have R{p}(h:p∈I):p.2.2∈E := by simpa[I]using h
 rw[←sum_subset (s₁ :=I.image K) (fun _ h=>by
   rcases mem_image.mp h with⟨⟨a, s, e⟩, p, rfl⟩; rw[sS]
   cases b<;>[exact L.mpr ⟨a, _, e, fun _=>depthSlice_ne_mid n _ _, R p, rfl⟩;
    exact W.mpr ⟨a, s, d, e, D, le_rfl, R p, rfl⟩])
  (fun s u Q=>by
   have N a y e (h:e∈E):K (a, y, e)≠s := fun r=>Q (mem_image.mpr ⟨_, by simp[I, h], r⟩); cases g:b
   · obtain⟨a, j, e, O, y, rfl⟩ := L.mp (g▸(sS s).mp u)
     have X:j.1≠0∧j.1+1≠n := ⟨fun r=>N a false e y (by simp[K, g,
      show P ⟨0, D⟩ false=j from Fin.ext r.symm]), fun r=>N a true e y
      (by simp[K, g, show P ⟨0, D⟩ true=j from Fin.ext (by dsimp[P, depthSlice]; omega)])⟩
     suffices ∀ i, (z2 a j^e) (o i)=o i by
      simp_rw[F, c4_F, colorStep, this, sub_self]
     intro i; ext1; rw[sliceTurn_pow_val, if_neg]; intro x; have := j.2; have v := (J k i a).1
     simp only[(ho g).1, ite_true, Bool.and_eq_true, contains_iff_mem, List.mem_cons,
      not_mem_nil, or_false, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]at v
     simp only[inSliceLayer, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, X.1, X.2,
      false_and, or_false, sliceCoord, C]at x
     rcases v.1 with r|r|r|r|r<;>rw[r]at x<;>dsimp[embVal]at x<;>[omega;
      omega; (cases m:T<;>[exact O m (by omega);
       exact absurd ((ho g).2 m▸v.2.resolve_left (not_not.mpr r)) (by simp)]); omega; omega]
   · obtain⟨a, y, w, e, p, x, z, rfl⟩ := W.mp (g▸(sS s).mp u)
     have P := (hw g).2.2.2; rw[show F c-F (colorStep n c _)=_ from
      orb24_single_step k l [4] a y e o _ c (by simp) (B z).1 (B z).2
       (fun i=>Subtype.ext<|by rw[wideTurn_pow_val, V g a y w p x i,
        if_neg (show w≠d from fun r=>N a y e z (by dsimp only[K]; rw[if_pos g, r])),
        apply_ite Subtype.val]) ⟨t, he⟩]
     exact sum_eq_zero fun j _=>by
      have x := beq_iff_eq.mp<|(J k j a).2 l (by fin_cases l<;>simp at P ⊢)
       y (by cases y<;>simp) e (by rcases B z with⟨_, _⟩; interval_cases e<;>simp)
      dsimp only[c4_p]at x; rw[←x]; simp),
  sum_image fun _ p _ x e=>by
   let u := B (R p); let v := B (R x)
   cases g:b<;>simp only[K, g, ite_true, Bool.false_eq_true, ite_false]at e
   · rcases sliceTurn_param_inj hn u.1 u.2 v.1 v.2 e with⟨a, y, r⟩
     exact Prod.ext a (Prod.ext (Prod.mk.inj (depthSlice_inj n y)).2 r)
   · rcases wideTurn_param_inj hn D le_rfl D le_rfl u.1 u.2 v.1 v.2 e with⟨a, y, _, r⟩
     exact Prod.ext a (Prod.ext y r), sum_congr rfl fun p x=>show F c-F (colorStep n c (K p))=_ from
   orb24_single_step k l M p.1 p.2.1 p.2.2 o (K p) c
   (by cases b<;>simp[M]) (B (R x)).1 (B (R x)).2 (fun i=>Subtype.ext<|by
    rw[apply_ite Subtype.val]; cases g:b<;>simp only[K, M, g, ite_true, Bool.false_eq_true,
    ite_false]
    · rw[sliceTurn_pow_val]; refine congrArg (if ·=true then _ else _) (Bool.eq_iff_iff.mpr ?_)
      have v := (J k i p.1).1; simp only[(ho g).1, ite_true, Bool.and_eq_true,
       contains_iff_mem, List.mem_cons, not_mem_nil, or_false]at v
      rw[inSliceLayer_depthSlice, C]; dsimp only[embVal, depthVal]
      rcases v.1 with r|r|r|r|r<;>(rw[r]; cases p.2.1<;>simp<;>omega)
    · rw[wideTurn_pow_val, V g p.1 p.2.1 d D le_rfl i, if_pos rfl])
   ⟨t, he⟩, sum_comm]; dsimp only[F, c4_F]; rw[mul_sum]
 refine sum_congr rfl fun j _=> ?_; split_ifs<;>[skip; simp]
 rw[←Int.cast_sum, ←Int.cast_mul]; congr 1; rw[←hk.2 j]
 simp_rw[I, sum_product, Fintype.sum_bool, Fin.sum_univ_three, show finRange 3=[0, 1, 2]from
  rfl]; cases q<;>simp[E, M, c4_p]<;>ring1
private lemma upper_model_run {n : ℕ} (hn : 2 ≤ n) (hbd24 : ∀ (kind : Fin 4) (i : Fin 24),
 |((orb24Pt kind i).1)| ≤ 4 ∧ |((orb24Pt kind i).2.1)| ≤ 4 ∧ |((orb24Pt kind i).2.2)| ≤ 4)
 (hsingle : ∀ (kind : Fin 4) (dip : Fin 3) (ms : List ℤ) (a : Fin 3) (sd : Bool) (e : ℕ) (emb :
 Fin 24 → Sticker n) (s : Equiv.Perm (Sticker n)) (c : Sticker n → Fin 6), ms = [4] ∨ ms = [3, 4] ∨
 ms = [2, 3, 4] → 1 ≤ e → e ≤ 3 → (∀ i : Fin 24, s (emb i) = if ms.any (fun m => symCoord a
 (orb24Pt kind i) == (if sd then 1 else -1) * m) then ⟨axisRotPow a e (emb i).1, by
  have : ∀ m p, p ∈ stickerFinset n → axisRotPow a m p ∈ stickerFinset n := fun m => by
   induction m with
   | zero => exact fun _ h => h
   | succ m ih => exact fun p h => axisRot_mem_stickerFinset a (ih p h)
  exact this e (emb i).1 (emb i).2⟩ else emb i) →
 (∃ sh : Fin 3 → Fin (n / 2), ∀ i, (emb i).1 = embSymPt n sh (orb24Pt kind i)) →
 (∑ i : Fin 24, (if c (emb i) = 0 then (eigVec dip (orb24Pt kind i) : ℝ) else 0) -
  ∑ i : Fin 24, (if c (s (emb i)) = 0 then (eigVec dip (orb24Pt kind i) : ℝ) else 0)) =
 ∑ j : Fin 24, if c (emb j) = 0 then ((eigVec dip (orb24Pt kind j) - eigVec dip
 (if ms.any (fun m => symCoord a (orb24Pt kind j) == (if sd then 1 else -1) * m)
  then symActPow a (4 - e) (orb24Pt kind j) else orb24Pt kind j) : ℤ) : ℝ) else 0) :
 ∀ (kind : Fin 4) (dip : Fin 3) (isQ : Bool) (isW : Bool) (gam : ℤ) (emb : Fin 24 → Sticker n)
 (sh : Fin 3 → Fin (n / 2)), (isW = true → 2 ≤ (n / 2) ∧ (sh 1).1 = (n / 2) - 1) →
 (isW = false → kind.1 < 2) → (isW = true → 2 ≤ kind.1) → (∀ i, (emb i).1 = embSymPt n sh
 (orb24Pt kind i)) → (isW = true → dip ≠ 2) → (∀ i : Fin 24, ∃ h ∈ RubikGroup n, h (emb 0) =
 emb i) →
 let exps : List ℕ := if isQ then [1, 3] else [1, 2, 3]
 let ms : List ℤ := if isW then [2, 3, 4] else [3, 4]
 let S := if isW then (if isQ then wideQuarterGens n else wideGens n)
  else (if isQ then sliceQuarterGens n else singmasterGens n)
 ((((List.finRange 24).map fun i => eigVec dip (orb24Pt kind i)).sum == 0) && (((List.finRange
 24).map fun i => if symFacePt (orb24Pt kind i) == 0 then eigVec dip (orb24Pt kind i) else 0).sum
 != 0) && ((List.finRange 24).all fun j => let pj := orb24Pt kind j
  (([ms].map fun ms' => ((List.finRange 3).map fun a => ([false, true].map fun sd => (exps.map
  fun e =>
   let q := if ms'.any (fun m => symCoord a pj == (if sd then 1 else -1) * m) then symActPow a
    (4 - e) pj else pj
   eigVec dip pj - eigVec dip q).sum).sum).sum).sum) == gam * eigVec dip pj)) = true →
 colorSpectralGap n S ≤ (gam : ℝ) / (Nat.card S : ℝ) := by
 classical
 open Set Finset in
 let _ := hbd24; let _ := hsingle; have:1≤n/2 := by omega
 intro k V q w r o sh W I J H K L _ _ S O; have E:c4_m n w false q=S := by simp[c4_m, S]
 let b := ColorConfigs n; let d := RubikGroup n
 have c := (singmaster_generators_and_group_coincidence n hn).2.2.2.2.2.2.2
 let v := colorStep n; let F := c4_F k V o; let B := v (solvedColoring n)
 have T := toFinite S; have U := toFinite (SetLike.coe d)
 obtain⟨A, X⟩:∃ x, x=T.toFinset := ⟨_, rfl⟩; obtain⟨G, Y⟩:∃ x, x=U.toFinset := ⟨_, rfl⟩
 have M g:g∈G↔g∈d := by rw[Y]; exact U.mem_toFinset
 rcases c4_u hn le_rfl V w false q (by
   rw[E]; cases w<;>cases q<;>dsimp only[S, ite_true, Bool.false_eq_true, ite_false]
  <;>[skip; rw[←c.1]; rw[←c.2.1]; rw[←c.2.2.1]]<;>exact Subgroup.subset_closure)
  r H (fun h=>⟨(W h).1, (W h).2, J h, K h⟩) (fun h=>⟨I h, by simp⟩) L
  (by simpa[c4_p]using O) A (fun s=>by rw[X, E]; exact T.mem_toFinset) G M with⟨Z, N, D⟩
 let t := (Nat.card b:ℝ)⁻¹;let u := colorSecondMoment n F
 have P (w:_->ℝ):t*∑ᶠ x:b, w x.1=(Nat.card d:ℝ)⁻¹*∑ g∈G, w (B g) := by
  rw[←color_pullback_sum, Y]; exact congrArg (_*·) (finsum_finite_eq_sum U fun g=>w (B g))
 rcases card_rubik_color_ge_two hn with⟨_, _, _⟩; have Q:0<u := by
  rw[show u=_ from P fun x=>F x^2]; exact mul_pos (by positivity)
   (sum_sq_pos_of_exists G (fun g=>F (B g)) ⟨1, (M 1).mpr (one_mem _), N⟩)
 refine csInf_le ⟨0, fun _ ⟨_, _, _, e⟩=>e▸div_nonneg
  (mul_nonneg (by positivity) (finsum_nonneg fun _=>finsum_nonneg fun _=>sq_nonneg _))
  (mul_nonneg (by positivity) (finsum_nonneg fun _=>sq_nonneg _))⟩
  ⟨F, (mul_eq_zero.mp ((P F).trans (by rw[Z, mul_zero]))).resolve_left (by positivity),
   ⟨⟨_, 1, one_mem _, rfl⟩, N⟩, ((div_eq_iff Q.ne').mpr ?_).symm⟩
 unfold colorDirichlet; rw[finsum_finite_eq_sum T fun s=>∑ᶠ x:b, (F x.1-F (v x.1 s))^2, ←X,
  show((2:ℝ)*Nat.card S*Nat.card b)⁻¹=(Nat.card S:ℝ)⁻¹*(2:ℝ)⁻¹*t by simp only[t, mul_inv]; ring1,
  mul_assoc (_*_), mul_sum, sum_congr rfl fun s _=>show _=_*∑ g∈G, (F (B g)-F (B (g*s)))^2
   from P fun x=>(F x-F (v x s))^2, ←mul_sum, mul_assoc,
  mul_left_comm (2:ℝ)⁻¹, D, show u=_ from P fun x=>F x^2, div_eq_mul_inv]; dsimp only[F, B, v];
  ring1
private lemma orb24_trans {n : ℕ} (hn : 2 ≤ n) (hbd24 : ∀ (kind : Fin 4) (i : Fin 24),
 |((orb24Pt kind i).1)| ≤ 4 ∧ |((orb24Pt kind i).2.1)| ≤ 4 ∧ |((orb24Pt kind i).2.2)| ≤ 4) : ∀
 (kind : Fin 4) (emb : Fin 24 → Sticker n), (kind = 0 → ∀ i, emb i = corEmb hn ⟨i.1 / 3, by omega⟩
 ((i.1 % 3 : ℕ) : ZMod 3)) → (kind = 1 → ∃ ho : Odd n, ∀ i, emb i = midEmb hn ho ⟨i.1 / 2, by omega⟩
 (i.1 % 2 == 1)) → (kind = 2 → ∃ (r : Fin (n / 2)) (hr : 1 ≤ r.1), ∀ i, emb i = symOrbEmb hn 2
 (by simp) r r hr (by simp) i) → (kind = 3 → ∃ (ho : Odd n) (r : Fin (n / 2)) (hr : 1 ≤ r.1), ∀ i,
 emb i = symOrbEmb hn 3 (fun _ => ho) r r hr (by simp) i) → ∀ i : Fin 24, ∃ h ∈ RubikGroup n,
 h (emb 0) = emb i := by
 open List in
 intro k b k0 k1 k2 k3 i
 let W (t:Fin 4) (j:Fin 24):List (List (Fin 36)):=match t with
  | 0=>let u:Fin 8:=⟨j.1/3,by omega⟩
    let b:=(if u=4 then[2]else corS1 u)++[3,8];[b,b++[1,9],b++[0,4]]
  | 1=>let u:Fin 12:=⟨j.1/2,by omega⟩
    let b:=(if u=2 then[1,5]else midS1 u)++[4];[b,b++[0,11,4]]
  | 2=>[[],xS1 j++wX]|3=>[[],plusS1 j++wPlus]
 have h:((finRange 24).all fun j=>(W k j).any fun w=>(symEval w (orb24Pt k 0)==orb24Pt k j)&&
  w.all fun c=>Nat.ble (codeSh c).1 (if k.1<2 then 0 else 1))=true:=by fin_cases k<;>rfl
 simp only[all_eq_true,any_eq_true,mem_finRange,true_implies,Bool.and_eq_true,beq_iff_eq,
  Nat.ble_eq]at h;rcases h i with⟨w,_,E,D⟩
 have G S A B (H:∀ j,(b j).1=embSymPt n S (orb24Pt k j)) :
   ∃ h∈RubikGroup n,h (b 0)=b i:=⟨_,realizeWord_mem_rubik n S w,Subtype.ext<|by
  let p:=orb24Pt k 0;have P:p=if k=0 then(-3,-3,-4)else if k=1 then(-3,-4,0)
   else if k=2 then(-2,-4,-2)else(-2,-4,0):=by fin_cases k<;>rfl
  have N:(|p.1|≠1∧|p.2.1|≠1∧|p.2.2|≠1)∧((if k.1<2 then 1 else 2)≤1 ->
   |p.1|≠2∧|p.2.1|≠2∧|p.2.2|≠2):=by fin_cases k<;>rw[P]<;>dsimp<;>norm_num
  have M:embSymPt n S p∈stickerFinset n:=by rw[←H 0];exact(b 0).2
  rw[show b 0=⟨_,M⟩from Subtype.ext (H 0),realizeWord_embSym hn S _ A B
   (by split_ifs<;>omega) w (fun c m=>by have:=D c m;split_ifs at *<;>omega)
   (hbd24 k 0) (fun _=>N.1) N.2 M,E,H i]⟩
 let z:Fin 3->Fin (n/2):=fun _=>⟨0,by omega⟩;fin_cases k
 · exact G z rfl (by simp) fun j=>by
    rw[k0 rfl j];exact congrArg (embSymPt n _<|corSymPt _ ·)
     (Fin.ext (Nat.mod_eq_of_lt (show j.1 % 3<3 by omega)))
 · rcases k1 rfl with⟨_,e⟩;exact G z rfl (by simp) fun j=>by rw[e j];rfl
 · rcases k2 rfl with⟨r,d,e⟩;exact G (mkShMap hn r r) rfl (fun _=>d) fun j=>by rw[e j];rfl
 · rcases k3 rfl with⟨_,r,d,e⟩;exact G (mkShMap hn r r) rfl (fun _=>d) fun j=>by rw[e j];rfl
private lemma wide_eq_singmaster_of_d1 {n : ℕ} (hd_eq : n / 2 = 1) :
 wideGens n = singmasterGens n ∧ wideQuarterGens n = sliceQuarterGens n := by
 have A a s:=wideTurn_one n a s (by omega)
 have E{P:ℕ->Prop}:{g|∃ a s w e x,1≤w∧w≤n/2∧P e∧IsWideTurn n a s w x∧g=x^e}=
   {g|∃ a,∃ k:Fin n,∃ e x,2*k.1+1≠n∧P e∧IsSliceTurn n a k x∧g=x^e}:=Set.ext fun _=>
  ⟨fun⟨a,s,w,e,_,_,_,p,t,r⟩=>
    let k:=depthSlice n ⟨0,by omega⟩ s
    ⟨a,k,e,_,depthSlice_ne_mid n _ s,p,isSliceTurn_sliceTurn n a k,
     by rw[r,isWideTurn_eq t,show w=1 by omega,A]⟩,
   fun⟨a,k,e,_,K,p,t,r⟩=>let⟨u,s,q⟩:=depthSlice_surj k K
    ⟨a,s,1,e,_,le_rfl,by omega,p,isWideTurn_wideTurn n a s 1,
     by rw[r,isSliceTurn_eq t,←q,show u=⟨0,by omega⟩from Fin.ext (by omega),←A]⟩⟩
 exact⟨by simpa only[wideGens,singmasterGens,and_assoc]using E (P:=fun e=>1≤e∧e≤3),E⟩
private lemma allSlice_gap_ub {n : ℕ} (hn : 2 ≤ n) (isQ : Bool) :
 let S := if isQ then allSliceQuarterGens n else allSliceGens n
 cayleySpectralGap n (AllSliceRubikGroup n) S ≤ 2 / (3 * (n : ℝ)) := by
 classical
 intro S; let C (i:Fin 24) := corEmb hn ⟨i.1/3, by omega⟩ (i.1 % 3:ℕ)
 have A:Nat.card S=(if isQ then 6 else 9)*n := by
  have c := gen_set_irrefl_symm_card hn; cases isQ; exacts[c.2.2.2.2.1.2.2, c.2.2.2.2.2.2.2]
 rcases c4_u hn (Subgroup.closure_mono (singmasterGens_sub_allSlice n)) (k := 0)
  (if isQ then 1 else 0) false true isQ (fun _ h=>Subgroup.subset_closure<|by
   cases isQ; exacts[h, allSliceQuarterGens_sub_allSlice n h]) (if isQ then 4 else 6)
  (o := C) (fun i=>congrArg (embSymPt n _<|corSymPt _ ·)
   (Fin.ext (Nat.mod_eq_of_lt (show i.1 % 3<3 by omega))))
  (by simp) (by simp) (orb24_trans hn orb24Pt_bounds 0 C (fun _ _=>rfl) (by simp) (by simp)
   (by simp)) (by cases isQ<;>rfl) S.toFinset (by simp[c4_m, S])
  (AllSliceRubikGroup n:Set _).toFinset (fun _=>Set.mem_toFinset)with⟨M, N, D⟩
 refine(cayleySpectralGap_le_of_witness n _ S (by rw[A]; cases isQ<;>dsimp<;>omega) _ M
  ⟨1, Set.mem_toFinset.mpr (one_mem _), N⟩ D.le).trans (le_of_eq ?_)
 rw[A]; cases isQ<;>(dsimp; push_cast; rw[div_eq_div_iff (by positivity) (by positivity)]; ring1)
private lemma c5_n {A : Type} [Finite A] {f : A → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ ∑ᶠ x, f x := by
  cases nonempty_fintype A;rw [finsum_eq_sum_of_fintype];exact Finset.sum_nonneg fun x _ => h x
private lemma c5_f {A : Type} [Finite A] (c : ℝ) (f : A → ℝ) : c * (∑ᶠ x, f x) = ∑ᶠ x, c * f x := by
  cases nonempty_fintype A;simp only [finsum_eq_sum_of_fintype,Finset.mul_sum]
private lemma c5_i {A : Type} [Finite A] (p : A → Prop) [DecidablePred p] (c : ℝ) : (∑ᶠ x, if p x
    then c else 0) = Nat.card {x // p x} * c := by
  cases nonempty_fintype A;classical
  simp [finsum_eq_sum_of_fintype, ← Finset.sum_filter,Nat.card_eq_fintype_card,
    Fintype.card_subtype]
private lemma c5_a {G H : Type} [Group G] [Group H] [Finite G] [Finite H] (o : G →* H) (u :
  Function.Surjective o) (f : H → ℝ) : (Nat.card G : ℝ)⁻¹ * (∑ᶠ g, f (o g)) = (Nat.card H : ℝ)⁻¹ *
    ∑ᶠ h, f h := open Finset Fintype in
  by cases nonempty_fintype G; cases nonempty_fintype H; classical
  let s h := (u h).choose; have q (p : o.ker × H) : o (p.1.1 * s p.2) = p.2 := by
    simp [s, o.mem_ker.mp p.1.2, (u p.2).choose_spec]
  let e : o.ker × H ≃ G := ⟨fun p => p.1.1 * s p.2, fun g => ⟨⟨g * (s (o g))⁻¹, o.mem_ker.mpr
  (by simp [s, (u _).choose_spec])⟩, o g⟩, fun p => Prod.ext (Subtype.ext
  (by dsimp only; rw [q p, mul_inv_cancel_right])) (q p), fun _ => inv_mul_cancel_right _ _⟩
  have : (card o.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr card_ne_zero
  simp only [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype, ← card_congr e, card_prod, ←
  e.sum_comp fun g => f (o g), show ∀ p, f (o (e p)) = f p.2 from fun p => congrArg f (q p),
  sum_prod_type, sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul]; field_simp
private lemma c5_p {G : Type} [Group G] [Finite G] (q : G → ℝ) : (∀ u, -(∑ᶠ g, q g ^ 2) ≤ ∑ᶠ g, q g
  * q (g * u)) ∧ ∀ x : G, x ^ 4 = 1 → -(∑ᶠ g, q g ^ 2) ≤ ∑ e ∈ ({1, 2, 3} : Finset ℕ), ∑ᶠ g, q g * q
      (g * x ^ e) := open Finset in
  by
  cases nonempty_fintype G; simp only [finsum_eq_sum_of_fintype]
  have s u (f : G → ℝ) : ∑ g, f (g * u) = ∑ g, f g := Equiv.sum_comp (Equiv.mulRight u) f
  refine ⟨fun u => ?_, fun x A => ?_⟩
  · have h := sum_nonneg fun g (_ : g ∈ univ) => sq_nonneg (q g + q (g * u))
    simp only [add_sq, mul_assoc, sum_add_distrib, ← mul_sum, s u fun g => q g ^ 2] at h; linarith
  · have p j d : ∑ g, q (g * x ^ j) * q (g * x ^ (j + d)) = ∑ g, q g * q (g * x ^ d) := by
      simpa only [mul_assoc, ← pow_add] using s (x ^ j) fun g => q g*q (g*x ^ d)
    have : ∑ g, q g*q (g*x ^ 3) = ∑ g, q g*q (g*x ^ 1) := by
      rw [pow_one, ← s x fun g => q g*q (g*x ^ 3)]; exact sum_congr rfl fun _ _ => by
        rw [mul_assoc, ← pow_succ', A, mul_one, mul_comm]
    have h := sum_nonneg fun g (_ : g ∈ univ) => sq_nonneg (q g+q (g*x ^ 2)+(q (g*x ^ 1)+q
      (g*x ^ 3)))
    simp only [add_sq, mul_add, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, fun k => s (x ^ k)
      fun g => q g ^ 2, (p 1 1 : ∑ g, _*q (g*x ^ 2)=_), (p 2 1 : ∑ g, _*q (g*x ^ 3)=_),
      (p 1 2 : ∑ g, _*q (g*x ^ 3)=_), mul_comm (q (_*x ^ 2)) (q (_*x ^ 1))] at h
    rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]; linarith
private def c5_g (n : ℕ) (w q : Bool) := if w then if q then wideQuarterGens n else wideGens n else
  if q then sliceQuarterGens n else singmasterGens n
private def c5_e (q : Bool) : Finset ℕ := if q then {1, 3} else {1, 2, 3}
private lemma c5_b {q : Bool} {e : ℕ} (h : e ∈ c5_e q) : 1 ≤ e ∧ e ≤ 3 := by
  cases q <;> simp only [c5_e,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,
    Finset.mem_singleton] at h <;> omega
private def c5_v (n : ℕ) (w : Bool) (r : Fin (n / 2)) (a : Fin 3) (d : Bool) := if w then wideTurn n
  a d (r.1 + 1) else sliceTurn n a (depthSlice n r d)
private lemma c5_m {n : ℕ} (a : Fin 3) (r : Fin (n / 2)) (d : Bool) {e : ℕ} (u : 1 ≤ e) (v : e ≤ 3)
    : sliceTurn n a (depthSlice n r d) ^ e ∈ RubikGroup n := Subgroup.subset_closure
  ⟨a, _, e, _, depthSlice_ne_mid n _ _, u, v, isSliceTurn_sliceTurn _ _ _, rfl⟩
private lemma c5_q {n : ℕ} (a : Fin 3) (r : Fin (n / 2)) (d : Bool) : sliceTurn n a (depthSlice n r
    d) = qtmMove n r (encLoc a d false) := by
  fin_cases a <;> cases d <;> simp [qtmMove,encLoc,locAxis,locSide,locIsInv]
private lemma c5_c {n : ℕ} (m : 2 ≤ n) (w q : Bool) : Nat.card (c5_g n w q) = (if q then 12 else 18)
    * (n / 2) ∧ 0 < Nat.card (c5_g n w q) ∧ c5_g n w q ⊆ (RubikGroup n : Set _) ∧ ∀ g ∈ c5_g n w q,
    g⁻¹ ∈ c5_g n w q := open Subgroup in by
  rcases gen_set_irrefl_symm_card m with ⟨a,b,c,d,_⟩
  rcases (singmaster_generators_and_group_coincidence n m).2.2.2.2.2.2.2 with ⟨x,y,z,_⟩
  have h : Nat.card (c5_g n w q)=(if q then 12 else 18)*(n / 2):=by
    cases w <;> cases q;exacts [a.2.2,b.2.2,c.2.2,d.2.2]
  refine ⟨h,by rw [h];split_ifs <;> omega, ?_, ?_⟩ <;> cases w <;> cases q
  exacts [subset_closure,x ▸ subset_closure,y ▸ subset_closure,z ▸ subset_closure,a.2.1,b.2.1,
    c.2.1,d.2.1]
private lemma c5_l {n : ℕ} (h : 2 ≤ n) (w q : Bool) : let S := c5_g n w q; let G := RubikGroup n
    cayleySpectralGap n G S ≤ colorSpectralGap n S ∧ cayleyMinEigenvalue n G S ≤ colorMinEigenvalue
    n S ∧ cayleyLogSobolev n G S ≤ colorLogSobolev n S ∧ ∀ t, colorTVDist n S t ≤ cayleyTVDist n G S
    t := let p := (c5_c h w q).2; schreier_transfers n _ (card_rubik_color_ge_two h).2.2 p.1 p.2.1
private lemma c5_s {n : ℕ} (h : 2 ≤ n) (w q : Bool) (z : Equiv.Perm (Sticker n) → ℝ) : ∑ᶠ s : c5_g n
    w q, z s.1 = ∑ r, ∑ a, ∑ d, ∑ e ∈ c5_e q, z (c5_v n w r a d ^ e) := open Finset Fintype in
  by classical
  let g (x : Fin (n / 2) × Fin 3 × Bool × c5_e q) := c5_v n w x.1 x.2.1 x.2.2.1 ^ x.2.2.2.1
  have C : Function.Injective g := fun ⟨r, _, u, _, p⟩ ⟨v, _, y, _, s⟩ B => by
    rcases c5_b p, c5_b s with ⟨⟨a, b⟩, c, d⟩; cases w
    · rcases sliceTurn_param_inj h a b c d B with ⟨rfl, k, rfl⟩
      cases @depthSlice_inj n (r, u) (v, y) k; rfl
    · rcases wideTurn_param_inj h (by omega) (by omega) (by omega) (by omega) a b c d B with
        ⟨rfl, rfl, _, rfl⟩; exact Prod.ext (Fin.ext (by omega)) rfl
  have f := Set.toFinite (c5_g n w q)
  have m : univ.image g = f.toFinset := eq_of_subset_of_card_le (fun _ E => by
      rcases mem_image.mp E with ⟨⟨r, a, A, e, B⟩, _, rfl⟩
      have b := c5_b B; have d := depthSlice_ne_mid n r A; refine f.mem_toFinset.mpr ?_
      have i (h : q = true) : e = 1 ∨ e = 3 := by subst h; simpa [c5_e] using B
      cases w <;> [have t := isSliceTurn_sliceTurn n a (depthSlice n r A); have t :=
        isWideTurn_wideTurn n a A (r.1 + 1)] <;> cases q
      exacts [⟨a, _, e, _, d, b.1, b.2, t, rfl⟩, ⟨a, _, e, _, d, i rfl, t, rfl⟩, ⟨a, A, _, e, _,
        by omega, by omega, b.1, b.2, t, rfl⟩, ⟨a, A, _, e, _, by omega, by omega, i rfl, t, rfl⟩])
    (by simp only [card_image_of_injective _ C, ← natCard_finite_eq f, card_prod,
          (c5_c h w q).1, card_univ, Fintype.card_fin, card_bool, card_coe, show (c5_e q).card = if
       q then 2 else 3 by cases q <;> rfl]
        split_ifs <;> omega)
  simp only [finsum_finite_eq_sum f z, ← m, sum_image fun _ _ _ _ h => C h, sum_prod_type,
  univ_eq_attach, g]
  refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_congr rfl fun A _ => (c5_e
    q).sum_attach fun e => z (c5_v n w r a A ^ e)
private lemma c5_u {n : ℕ} (i : 2 ≤ n) (q : Bool) :
    let A := colorSpectralGap n; (Odd n → A (c5_g n
  false q) ≤ (if q then 1 else 2) / ((if q then 3 else 9) * ((n : ℝ) - 1))) ∧ A (c5_g n true q) ≤ 2
    / (3 * n) ∧ A (c5_g n false q) ≤ 2 / (3 * n) := open Bool Nat in by
  intro A; have c := upperEigCheck_true; simp only [upperEigCheck, and_eq_true] at c
  have z {a b d} (x : (a=true ∧ b=true) ∧ d=true) : (a && b && d)=true := by
    rwa [and_eq_true, and_eq_true]
  rcases c with ⟨⟨⟨⟨⟨⟨⟨F, G⟩, H⟩, I⟩, X⟩, Y⟩, Z⟩, d⟩
  have L := orb24_trans i orb24Pt_bounds
  have K := upper_model_run i orb24Pt_bounds (@orb24_single_step n)
  let B : Fin 3 → Fin (n / 2) := fun _ => ⟨0, by omega⟩
  have J w (x y : ℤ) (U : A (c5_g n w false) ≤ x / Nat.card (c5_g n w false)) (V : A (c5_g n w true)
    ≤ y / Nat.card (c5_g n w true)) : A (c5_g n w q) ≤ (if q then (y : ℝ) / 12 else (x : ℝ) / 18) /
      (n / 2 : ℕ) := by
    cases q <;> [rwa [(c5_c i w false).1, if_neg nofun, cast_mul, ← div_div] at U; rwa [(c5_c i w
      true).1, if_pos rfl, cast_mul, ← div_div] at V]
  have W {w} (h : Even n) (u : A (c5_g n w q) ≤ (if q then (4 : ℤ) / (12 : ℝ) else (6 : ℤ) / 18) /
    (n / 2 : ℕ)) : A (c5_g n w q) ≤ 2 / (3*n) := u.trans_eq
      (by
    rcases h with ⟨k, rfl⟩; rw [show (k+k) / 2=k by omega, ← two_mul]; cases q <;>
      simp only [ite_true, false_eq_true, ite_false, cast_mul, cast_ofNat, Int.cast_ofNat,
      div_eq_mul_inv, mul_inv] <;> ring1)
  have M k a b g h E P T u v (m : k.1 < 2) := J false g h (K k a false false g E B nofun (fun _ =>
    m) nofun P nofun T (z u))
    (K k b true false h E B nofun (fun _ => m) nofun P nofun T (z v))
  have N (h : Odd n) : A (c5_g n false q) ≤ (if q then 1 else 2) / ((if q then 3 else 9)*((n : ℝ)
    - 1)) := (M 1 2 2 2 2 _ (fun _ => rfl) (L 1 _ nofun (fun _ => ⟨h, fun _ => rfl⟩) nofun nofun) H
    I (by omega)).trans_eq (by
        rcases h with ⟨k, rfl⟩; rw [show (2*k+1) / 2=k by omega]; cases q <;>
          simp only [ite_true, false_eq_true, ite_false, cast_add, cast_mul, cast_ofNat, cast_one,
          Int.cast_ofNat, add_sub_cancel_right, div_eq_mul_inv, mul_inv] <;> ring1)
  have O : A (c5_g n false q) ≤ 2 / (3*n) := (even_or_odd n).elim (fun h =>
    let D (k : Fin 24) := corEmb i ⟨k.1 / 3, by omega⟩ ((k.1 % 3 : ℕ) : ZMod 3)
    W h (M 0 0 1 6 4 D (fun k => congrArg (fun
      z => embSymPt n B (corSymPt _ z)) (Fin.ext (ZMod.val_natCast_of_lt (mod_lt k.1
      (by omega : 0 < 3))))) (L 0 D (fun _ _ => rfl) nofun nofun nofun) F G (by omega))) fun h =>
    (N h).trans (by
      have : (3 : ℝ) ≤ n := by exact_mod_cast (by rcases h with ⟨_, rfl⟩; omega : 3 ≤ n)
      cases q <;> simp only [ite_true, false_eq_true, ite_false] <;> rw [div_le_div_iff₀
        (by linarith) (by linarith)] <;> linarith)
  refine ⟨N, ?_, O⟩; by_cases Q : 2 ≤ n / 2
  · let r : Fin (n / 2) := ⟨n / 2 - 1, by omega⟩; have R : 1 ≤ r.1 := by dsimp only [r]; omega
    let C := mkShMap i r r; have S k a g h E (p : ∀ i, (E i).1=embSymPt n C _) T u v (m : 2 ≤ k.1)
        (o : a ≠ 2) := J true g h (K k a false true g E C (fun _ => ⟨Q, rfl⟩) nofun (fun _ => m) p
      (fun _ => o) T (z u)) (K k 1 true true h E C (fun _ => ⟨Q, rfl⟩) nofun (fun _ => m) p nofun T
      (z v))
    refine (even_or_odd n).elim (fun h => W h (S 2 0 6 4 _ (fun _ => rfl) (L 2 _ nofun nofun (fun _
      => ⟨r, R, fun _ => rfl⟩) nofun) X Y le_rfl nofun)) fun h => (S 3 1 4 2 _ (fun _ => rfl) (L 3 _
      nofun nofun nofun (fun _ => ⟨h, r, R, fun _ => rfl⟩)) Z d (by omega) nofun).trans (by
          have : (n : ℝ) ≤ 3*(n / 2 : ℕ) ∧ (0 : ℝ) < n :=
            ⟨by exact_mod_cast (by omega : n ≤ 3*(n / 2)), by positivity⟩
          cases q <;> simp only [ite_true, false_eq_true, ite_false, Int.cast_ofNat] <;> rw
            [div_le_div_iff₀ (by positivity) (by positivity)] <;> linarith)
  · rcases wide_eq_singmaster_of_d1 (n := n) (by omega) with ⟨a, b⟩
    rwa [show c5_g n true q=c5_g n false q by cases q <;> simp [c5_g, a, b]]
private lemma c5_h {n : ℕ} (h : 2 ≤ n) {c : ℝ} (d : 0 < c) : 1 / (c * n) ≤ 1 / (2 * c * (n / 2 : ℕ))
    := have : (0 : ℝ) < (n / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  one_div_le_one_div_of_le (by positivity)
    (by nlinarith [(by exact_mod_cast (by omega : 2 * (n / 2) ≤ n) : 2 * ((n / 2 : ℕ) : ℝ) ≤ n)])

/-- Explicit quantitative two-sided bounds on the spectral gap `spectralGap n` of the `n x n x n`
Rubik's cube under fixed-center slice half-turn Singmaster moves for every `n >= 2`, with the
sharper `2 / (9 * (n - 1)) <= 1 / (3 * n)` upper bound for all odd `n >= 3`. -/
theorem spectralGap_explicit_bounds :
    (∀ n : ℕ, 2 ≤ n →
      1 / (2484 * (n : ℝ)) ≤ spectralGap n ∧ spectralGap n ≤ 2 / (3 * (n : ℝ))) ∧
    (∀ n : ℕ, 3 ≤ n → Odd n →
      spectralGap n ≤ 2 / (9 * ((n : ℝ) - 1)) ∧ 2 / (9 * ((n : ℝ) - 1)) ≤ 1 / (3 * (n : ℝ))) :=
  ⟨fun n h => ⟨(c5_h h (by norm_num)).trans (le_of_eq_of_le (by norm_num) (all_models_lower_bounds
  h).1), (c5_l h false false).1.trans (c5_u h false).2.2⟩, fun n h o =>
    have d : 2 ≤ n := by omega
    ⟨(c5_l d false false).1.trans ((c5_u d false).1 o), by
      have : (3 : ℝ) ≤ n := by exact_mod_cast h
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith⟩⟩

/-- Resolution of MathOverflow 438553 (Mark S, 2023): the spectral gap of the `n x n x n` Rubik's
cube Cayley graph closes at sharp rate `Theta(1 / n)` for all `n >= 2`, and in particular
converges to `0` as `n -> infinity`. -/
theorem mathoverflow_438553 :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ n : ℕ, 2 ≤ n → c₁ / (n : ℝ) ≤ spectralGap n ∧ spectralGap n ≤ c₂ / (n : ℝ)) ∧
    Filter.Tendsto spectralGap Filter.atTop (nhds 0) := open Filter in by
  have b := spectralGap_explicit_bounds.1
  exact ⟨⟨1 / 2484, 2 / 3, by norm_num, by norm_num, fun n h => by
      simpa only [div_div] using b n h⟩, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (2 / 3 : ℝ)) (eventually_atTop.mpr ⟨2, fun n h =>
    le_trans (by positivity) (b n h).1⟩) (eventually_atTop.mpr ⟨2, fun n h => (b n h).2.trans_eq (by
        rw [← div_div]; exact div_eq_mul_inv _ _)⟩)⟩

/-- Universal sharp `Theta(1 / n)` closure across all six Singmaster Cayley-graph models and all
four fixed-center `ColorConfigs n` Schreier models for every `n >= 2`. -/
theorem universal_spectral_gap_all_models (n : ℕ) (hn : 2 ≤ n) :
    (1 / (2484 * (n : ℝ)) ≤ spectralGap n ∧
      spectralGap n ≤ colorSpectralGap n (singmasterGens n) ∧
      colorSpectralGap n (singmasterGens n) ≤ 2 / (3 * (n : ℝ))) ∧
    (1 / (1656 * (n : ℝ)) ≤ cayleySpectralGap n (RubikGroup n) (sliceQuarterGens n) ∧
      cayleySpectralGap n (RubikGroup n) (sliceQuarterGens n) ≤
        colorSpectralGap n (sliceQuarterGens n) ∧
      colorSpectralGap n (sliceQuarterGens n) ≤ 2 / (3 * (n : ℝ))) ∧
    (1 / (9936 * (n : ℝ)) ≤ cayleySpectralGap n (RubikGroup n) (wideGens n) ∧
      cayleySpectralGap n (RubikGroup n) (wideGens n) ≤ colorSpectralGap n (wideGens n) ∧
      colorSpectralGap n (wideGens n) ≤ 2 / (3 * (n : ℝ))) ∧
    (1 / (6624 * (n : ℝ)) ≤ cayleySpectralGap n (RubikGroup n) (wideQuarterGens n) ∧
      cayleySpectralGap n (RubikGroup n) (wideQuarterGens n) ≤
        colorSpectralGap n (wideQuarterGens n) ∧
      colorSpectralGap n (wideQuarterGens n) ≤ 2 / (3 * (n : ℝ))) ∧
    (1 / (2484 * (n : ℝ)) ≤ cayleySpectralGap n (AllSliceRubikGroup n) (allSliceGens n) ∧
      cayleySpectralGap n (AllSliceRubikGroup n) (allSliceGens n) ≤ 2 / (3 * (n : ℝ))) ∧
    (1 / (1656 * (n : ℝ)) ≤ cayleySpectralGap n (AllSliceRubikGroup n) (allSliceQuarterGens n) ∧
      cayleySpectralGap n (AllSliceRubikGroup n) (allSliceQuarterGens n) ≤ 2 / (3 * (n : ℝ))) := by
  rcases all_models_lower_bounds hn with ⟨_, a, b, c, d, e⟩; have u := c5_u hn; have t := c5_l hn
  exact ⟨⟨(spectralGap_explicit_bounds.1 n hn).1, (t false false).1, (u false).2.2⟩, ⟨(c5_h hn
    (by norm_num)).trans (le_of_eq_of_le (by norm_num) a), (t false true).1, (u true).2.2⟩, ⟨b, (t
    true false).1, (u false).2.1⟩, ⟨c, (t true true).1, (u true).2.1⟩, ⟨d, allSlice_gap_ub hn
    false⟩, ⟨e, allSlice_gap_ub hn true⟩⟩

/-- Projective slice-deletion and central-cross-deletion monotonicity of the unnormalized slice
half-turn and quarter-turn gaps on `RubikGroup n` and `ColorConfigs n`, cross-parity domination
`gap(2 * d + 1) <= gap(2 * d)`, and existence of positive finite rescaled thermodynamic limits
`0 < L_odd <= L_even` along the odd and even towers. -/
theorem projective_tower_and_thermodynamic_gap_limits :
    (∀ n : ℕ, 2 ≤ n →
      (((n / 2 + 1 : ℕ) : ℝ) * spectralGap (n + 2) ≤ ((n / 2 : ℕ) : ℝ) * spectralGap n) ∧
      (((n / 2 + 1 : ℕ) : ℝ) * colorSpectralGap (n + 2) (singmasterGens (n + 2)) ≤
        ((n / 2 : ℕ) : ℝ) * colorSpectralGap n (singmasterGens n)) ∧
      (((n / 2 + 1 : ℕ) : ℝ) *
          cayleySpectralGap (n + 2) (RubikGroup (n + 2)) (sliceQuarterGens (n + 2)) ≤
        ((n / 2 : ℕ) : ℝ) * cayleySpectralGap n (RubikGroup n) (sliceQuarterGens n)) ∧
      (((n / 2 + 1 : ℕ) : ℝ) * colorSpectralGap (n + 2) (sliceQuarterGens (n + 2)) ≤
        ((n / 2 : ℕ) : ℝ) * colorSpectralGap n (sliceQuarterGens n))) ∧
    (∀ d : ℕ, 1 ≤ d →
      spectralGap (2 * d + 1) ≤ spectralGap (2 * d) ∧
      colorSpectralGap (2 * d + 1) (singmasterGens (2 * d + 1)) ≤
        colorSpectralGap (2 * d) (singmasterGens (2 * d)) ∧
      cayleySpectralGap (2 * d + 1) (RubikGroup (2 * d + 1)) (sliceQuarterGens (2 * d + 1)) ≤
        cayleySpectralGap (2 * d) (RubikGroup (2 * d)) (sliceQuarterGens (2 * d)) ∧
      colorSpectralGap (2 * d + 1) (sliceQuarterGens (2 * d + 1)) ≤
        colorSpectralGap (2 * d) (sliceQuarterGens (2 * d))) ∧
    (∃ L_odd L_even L_odd_col L_even_col : ℝ,
      1 / 2484 ≤ L_odd ∧ L_odd ≤ L_even ∧ L_even ≤ 2 / 3 ∧ L_odd ≤ 2 / 9 ∧
      L_odd ≤ L_odd_col ∧ L_even ≤ L_even_col ∧ L_odd_col ≤ L_even_col ∧
      L_even_col ≤ 2 / 3 ∧ L_odd_col ≤ 2 / 9 ∧
      Filter.Tendsto (fun d : ℕ => ((2 * d : ℕ) : ℝ) * spectralGap (2 * d))
        Filter.atTop (nhds L_even) ∧
      Filter.Tendsto (fun d : ℕ => ((2 * d + 1 : ℕ) : ℝ) * spectralGap (2 * d + 1))
        Filter.atTop (nhds L_odd) ∧
      Filter.Tendsto
        (fun d : ℕ => ((2 * d : ℕ) : ℝ) * colorSpectralGap (2 * d) (singmasterGens (2 * d)))
        Filter.atTop (nhds L_even_col) ∧
      Filter.Tendsto
        (fun d : ℕ =>
          ((2 * d + 1 : ℕ) : ℝ) * colorSpectralGap (2 * d + 1) (singmasterGens (2 * d + 1)))
        Filter.atTop (nhds L_odd_col)) ∧
    (∃ Q_odd Q_even Q_odd_col Q_even_col : ℝ,
      1 / 1656 ≤ Q_odd ∧ Q_odd ≤ Q_even ∧ Q_even ≤ 2 / 3 ∧ Q_odd ≤ 1 / 3 ∧
      Q_odd ≤ Q_odd_col ∧ Q_even ≤ Q_even_col ∧ Q_odd_col ≤ Q_even_col ∧
      Q_even_col ≤ 2 / 3 ∧ Q_odd_col ≤ 1 / 3 ∧
      Filter.Tendsto
        (fun d : ℕ => ((2 * d : ℕ) : ℝ) *
          cayleySpectralGap (2 * d) (RubikGroup (2 * d)) (sliceQuarterGens (2 * d)))
        Filter.atTop (nhds Q_even) ∧
      Filter.Tendsto
        (fun d : ℕ => ((2 * d + 1 : ℕ) : ℝ) *
          cayleySpectralGap (2 * d + 1) (RubikGroup (2 * d + 1)) (sliceQuarterGens (2 * d + 1)))
        Filter.atTop (nhds Q_odd) ∧
      Filter.Tendsto
        (fun d : ℕ => ((2 * d : ℕ) : ℝ) * colorSpectralGap (2 * d) (sliceQuarterGens (2 * d)))
        Filter.atTop (nhds Q_even_col) ∧
      Filter.Tendsto
        (fun d : ℕ =>
          ((2 * d + 1 : ℕ) : ℝ) * colorSpectralGap (2 * d + 1) (sliceQuarterGens (2 * d + 1)))
        Filter.atTop (nhds Q_odd_col)) := open Finset Filter Real Equiv Subgroup Bool in by
  classical
  let R := RubikGroup; let C := ColorConfigs; let K := @Nat.card
  let j := universal_spectral_gap_all_models; let G := depthSlice; let I := sliceTurn
  let Y := solvedColoring; let N := colorStep; let F := colorSpectralGap
  let Z (q c : Bool) n := if c then F n (c5_g n false q) else cayleySpectralGap n (R n) (c5_g n
    false q)
  have t {n S} (hn : 2 ≤ n) (O : S = 2 ∨ S = 1 ∧ Even n) (q : Bool) :
    let m := n + S; (((m / 2 : ℕ) :
    ℝ) * Z q false m ≤ (n / 2 : ℕ) * Z q false n) ∧ ((m / 2 : ℕ) : ℝ) * Z q true m ≤ (n / 2 : ℕ) * Z
      q true n := by
    intro m; have g : (0 : ℤ) < n := Nat.cast_pos.mpr (by omega); have B : 2 ≤ m := by omega
    let L (x : ℤ) : ℤ := if 0 < x then x + S else if x < 0 then x - S else 0
    have z (J : Bool) {x v : ℤ} (_ : 0 < v) : (L x = if J then v + S else -(v + S)) ↔ x = if J then
        v else -v := by
      cases J <;> dsimp only [L] <;> split_ifs <;> omega
    let E (s : Sticker n) : Sticker m := ⟨fun a => L (s.1 a), by
      rcases (mem_stickerFinset_iff (by omega) s.1).mp s.2 with ⟨a, c, d⟩
      refine (mem_stickerFinset_iff (by omega) _).mpr ⟨a, ?_, fun b e => ?_⟩
      · rcases (abs_eq g.le).mp c with h | h <;> simp only [L, m, h,
          abs_eq (by positivity : (0 : ℤ) ≤ ↑(n + S))] <;> split_ifs <;> push_cast <;> omega
      · have := d b e; rw [abs_lt] at this; dsimp only [L, m]
        split_ifs <;> rcases O with rfl | ⟨rfl, _, rfl⟩ <;>
          exact ⟨by rw [abs_lt]; push_cast; omega, by push_cast; omega⟩⟩
    have Q : Function.Injective E := fun _ _ h => Subtype.ext (funext fun a => by
      have := congrFun (congrArg Subtype.val h) a; dsimp only [E, L] at this
      split_ifs at this <;> omega)
    have P a (r : Fin (m / 2)) J e s : (I m a (G m r J) ^ e) (E s) = if b : r.1 < n / 2 then E ((I n
        a (G n ⟨r.1, b⟩ J) ^ e) s) else E s := by
      ext1; rw [sliceTurn_pow_val]; by_cases b : r.1 < n / 2
      · have d : depthVal m r.1 = depthVal n r.1 + S ∧ 0 < depthVal n r.1 := by
          dsimp only [depthVal, m]; push_cast; omega
        rw [dif_pos b, show inSliceLayer m a (G m r J) (E s).1 = inSliceLayer n a (G n ⟨r.1, b⟩ J)
          s.1 from eq_iff_iff.mpr (by
            dsimp only [E]; rw [inSliceLayer_depthSlice, inSliceLayer_depthSlice, d.1, show (m : ℤ)
              = n + S by simp [m]]
            simp only [or_eq_true, and_eq_true, beq_iff_eq, z J d.2, z J g])]
        change _ = fun i => L _; rw [sliceTurn_pow_val]; split_ifs <;> [skip; rfl]
        have c x : L (-x) = -L x := by dsimp only [L]; split_ifs <;> omega
        dsimp only [E]; generalize s.1 = p; induction e with
        | zero => rfl
        | succ _ f => simp only [axisRotPow, f]; fin_cases a <;> ext i <;> fin_cases i <;>
            simp [axisRot, c]
      · have c : S = 2 ∧ r.1 = n / 2 := by
          dsimp only [m] at r; rcases O with rfl | ⟨rfl, _, rfl⟩ <;> omega
        have : (n : ℤ) = 2 * (n / 2 : ℕ) ∨ (n : ℤ) = 2 * (n / 2 : ℕ) + 1 := by
          exact_mod_cast (by omega : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1)
        rw [dif_neg b, if_neg]; dsimp only [G]; rw [inSliceLayer_depthSlice]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, c.2,
          show n / 2 ≠ 0 by omega, _root_.false_and, _root_.or_false]
        dsimp only [E, L, depthVal, m]; rw [c.1]
        cases J <;> split_ifs <;> push_cast <;> omega
    have u (g : R m) : ∃ h : R n, ∀ s, g.1 (E s) = E (h.1 s) := by
      rcases g with ⟨g, o⟩; dsimp only; induction o using closure_induction with
      | mem _ x =>
        rcases x with ⟨a, k, e, _, b, c, d, p, rfl⟩; obtain ⟨r, J, rfl⟩ := depthSlice_surj k b
        rw [isSliceTurn_eq p]; exact if f : r.1 < n / 2 then ⟨⟨_, c5_m a ⟨r.1, f⟩ J c d⟩, fun s =>
          by rw [P, dif_pos f]⟩ else ⟨1, fun s => by rw [P, dif_neg f]; rfl⟩
      | one => exact ⟨1, fun _ => rfl⟩
      | mul _ _ _ _ x y => exact ⟨x.choose * y.choose, fun s => by
          rw [Perm.mul_apply, y.choose_spec, x.choose_spec]; rfl⟩
      | inv p _ x => exact ⟨x.choose⁻¹, fun s => p.injective (by
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, x.choose_spec]
          exact congrArg E (by rw [← Perm.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel]; rfl))⟩
    have l g s : g.1 (E s) = E ((u g).choose.1 s) := (u g).choose_spec s
    let X : R m →* R n := ⟨⟨fun g => (u g).choose, Subtype.ext (Equiv.ext fun s => Q (l 1 s).symm)⟩,
      fun a b => Subtype.ext (Equiv.ext fun s => Q ((l (a * b) s).symm.trans
      (by change a.1 (b.1 _) = _; rw [l, l]; rfl)))⟩
    have w a (r : Fin (m / 2)) J e c d : (X ⟨_, c5_m a r J c d⟩).1 = if h : r.1 < n / 2 then I n a
        (G n ⟨r.1, h⟩ J) ^ e else 1 := Equiv.ext fun s => Q ((l ⟨_, c5_m a r J c d⟩ s).symm.trans
      (by rw [P]; split_ifs <;> rfl))
    have A : Function.Surjective X := fun ⟨v, o⟩ => by
      obtain ⟨_, ⟨g, rfl⟩, rfl⟩ : v ∈ X.range.map (R n).subtype := (closure_le _).mpr (by
        rintro _ ⟨a, k, e, _, b, c, d, p, rfl⟩; obtain ⟨r, J, rfl⟩ := depthSlice_surj k b
        rw [isSliceTurn_eq p]; exact ⟨_, ⟨⟨_, c5_m a ⟨r.1, by omega⟩ J c d⟩, rfl⟩, (w a ⟨r.1, _⟩ J e
          c d).trans (dif_pos r.2)⟩) o
      exact ⟨g, rfl⟩
    let T := c5_g m false q; let M := c5_g n false q
    have V := c5_c B false q; have W := c5_c hn false q
    have H (z : Perm (Sticker n) → ℝ) (o : z 1 = 0) : (∑ᶠ s : T, z (X ⟨s.1, V.2.2.1 s.2⟩).1) = ∑ᶠ t
        : M, z t.1 := by
      let p u := if h : u ∈ R m then z (X ⟨u, h⟩).1 else 0
      have f r a J e (k : e ∈ c5_e q) : p (c5_v m false r a J ^ e) = if h : r.1 < n / 2 then z (c5_v
          n false ⟨r.1, h⟩ a J ^ e) else 0 := by
        have b := c5_b k; dsimp only [p]
        rw [show c5_v m false r a J = I m a (G m r J) from rfl, dif_pos (c5_m a r J b.1 b.2), w a r
          J e b.1 b.2]; split_ifs; exacts [rfl, o]
      rw [show _ = ∑ᶠ s : T, p s.1 from finsum_congr fun s => (dif_pos (V.2.2.1 s.2)).symm, c5_s B
        false q p, c5_s hn false q z]
      let i : Fin (n / 2) ↪ Fin (m / 2) := ⟨fun r => ⟨r.1, by omega⟩, fun _ _ h => Fin.ext
        (Fin.mk.inj h)⟩
      rw [← sum_subset (subset_univ (univ.map i)) fun r _ h => sum_eq_zero fun a _ => sum_eq_zero
        fun J _ => sum_eq_zero fun e k => by rw [f r a J e k, dif_neg fun c =>
          h (mem_map.mpr ⟨⟨r.1, c⟩, mem_univ _, Fin.ext rfl⟩)], sum_map]
      exact sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_congr rfl fun J _ => sum_congr rfl
        fun e k => (f (i r) a J e k).trans (dif_pos r.2)
    let D {z} {t : Type} (X : Set t) (S : Set (Perm (Sticker z))) (o : t → _ → t) := sInf {r : ℝ | ∃
      f : t → ℝ, (∑ᶠ x : X, f x.1 = 0) ∧ (∃ x : X, f x.1 ≠ 0) ∧ r = ((2 : ℝ) * K S * K X)⁻¹ * (∑ᶠ s
      : S, ∑ᶠ x : X, (f x.1 - f (o x.1 s.1)) ^ 2) / ((K X : ℝ)⁻¹ * ∑ᶠ x : X, f x.1 ^ 2)}
    have b {u v} (A : Set u) (B : Set v) [Finite A] [Finite B] (c : 2 ≤ K B) (P : u → _ → u) (Q : v
      → _ → v) (d : ∀ x : B, Q x.1 1 = x.1) (p : u → v) (g : ∀ x : B, ∃ a : A, p a.1 = x.1) (i : ∀ o
        : _ → ℝ, (K A : ℝ)⁻¹ * (∑ᶠ a : A, o (p a.1)) = (K B : ℝ)⁻¹ * ∑ᶠ x : B, o x.1)
        (k : ∀ (s : T) (a : A), p (P a.1 s.1) = Q (p a.1) (X ⟨s.1, V.2.2.1 s.2⟩).1) :
        ((m / 2 : ℕ) : ℝ) * D A T P ≤ (n / 2 : ℕ) * D B M Q := by
      have := W.2.1; have := V.2.1; have U := Set.toFinite B
      rcases exists_zero_mean_ne_zero U.toFinset (by rwa [← natCard_finite_eq U]) with ⟨f, h, b, y,
        z⟩; have J : (K T : ℝ) * D A T P ≤ D B M Q * K M := (div_le_iff₀ (by positivity)).mp
        (le_csInf ⟨_, f, (finsum_finite_eq_sum U f).trans h, ⟨⟨b, U.mem_toFinset.mp y⟩, z⟩, rfl⟩ fun
          _ ⟨f, o, ⟨x, t⟩, e⟩ => e ▸ (div_le_iff₀ (by positivity)).mpr (by
            rcases g x with ⟨a, y⟩; have : 0 < K A := Nat.card_pos_iff.mpr ⟨⟨a⟩, ‹_›⟩
            let z u := (K B : ℝ)⁻¹ * ∑ᶠ b : B, (f b.1 - f (Q b.1 u)) ^ 2
            let SA : Set ℝ := {r : ℝ | ∃ h : u → ℝ, (∑ᶠ x : A, h x.1 = 0) ∧
              (∃ x : A, h x.1 ≠ 0) ∧ r = ((2 : ℝ) * K T * K A)⁻¹ *
              (∑ᶠ s : T, ∑ᶠ x : A, (h x.1 - h (P x.1 s.1)) ^ 2) /
              ((K A : ℝ)⁻¹ * ∑ᶠ x : A, h x.1 ^ 2)}
            have hbd : BddBelow SA := ⟨0, fun _ ⟨_, _, _, r⟩ => r ▸ div_nonneg
              (mul_nonneg (by positivity) (c5_n fun _ => c5_n fun _ => sq_nonneg _))
              (mul_nonneg (by positivity) (c5_n fun _ => sq_nonneg _))⟩
            have hmem : ((2 : ℝ) * K T * K A)⁻¹ *
                (∑ᶠ s : T, ∑ᶠ x : A, ((f ∘ p) x.1 - (f ∘ p) (P x.1 s.1)) ^ 2) /
                ((K A : ℝ)⁻¹ * ∑ᶠ x : A, (f ∘ p) x.1 ^ 2) ∈ SA :=
              ⟨f ∘ p, by simpa [show (K A : ℝ) ≠ 0 by positivity, o] using i f,
                ⟨a, fun h => t (y ▸ h)⟩, rfl⟩
            dsimp only [D]
            refine (mul_le_mul_of_nonneg_left (csInf_le hbd hmem) (by positivity)).trans_eq ?_
            dsimp only [Function.comp_apply]
            have hmul (x : ℝ) : ((2 : ℝ) * K T * K A)⁻¹ * x =
                ((2 : ℝ) * K T)⁻¹ * ((K A : ℝ)⁻¹ * x) := by rw [mul_inv, mul_assoc]
            rw [i fun x => f x ^ 2, hmul,
              c5_f, finsum_congr fun s : T => show _ = z (X ⟨s.1, V.2.2.1 s.2⟩).1 from
                (congrArg ((K A : ℝ)⁻¹ * ·) (finsum_congr fun a => by rw [k s a])).trans
                  (i fun x => (f x - f (Q x (X ⟨s.1, V.2.2.1 s.2⟩).1)) ^ 2),
              H z (by simp [z, d]), ← c5_f]
            have hKT : (K T : ℝ) ≠ 0 := by positivity
            have hKM : (K M : ℝ) ≠ 0 := by positivity
            simp only [inv_eq_one_div]; field_simp))
      rw [show K T = _ from V.1, show K M = _ from W.1] at J; cases q <;> simp only [ite_true,
        false_eq_true, ite_false, Nat.cast_mul, Nat.cast_ofNat] at J <;> linarith
    have x := card_rubik_color_ge_two hn; have y := c5_a X A
    let f (c : Sticker m → Fin 6) s := c (E s); have k (o : R m) : f (N m (Y m) o.1) = N n (Y n) (X
        o).1 := funext fun s => by
      have hm : (m : ℤ) = (n : ℤ) + S := by simp [m]
      have hz1 (x : ℤ) : L x = (n : ℤ) + S ↔ x = n := z true g
      have hz2 (x : ℤ) : L x = -((n : ℤ) + S) ↔ x = -n := z false g
      dsimp only [f, N, Y, colorStep]; rw [l o]
      dsimp only [solvedColoring, faceColor, E]
      simp only [hm, hz1, hz2]; rfl
    exact ⟨b (R m : Set _) (R n : Set _) x.1 (· * ·) (· * ·) (fun _ => mul_one _) (fun g => if h : g
      ∈ R m then (X ⟨g, h⟩).1 else 1) (fun h => let ⟨g, e⟩ := A h; ⟨g, (dif_pos g.2).trans (congrArg
      Subtype.val e)⟩) (fun z => (congrArg _ (finsum_congr fun g => congrArg z (dif_pos g.2))).trans
        (y fun h => z h.1)) (fun s g => by
          let hg : g.1 ∈ R m := g.2; let hs : s.1 ∈ R m := V.2.2.1 s.2
          let fn (x : Perm (Sticker m)) := if h : x ∈ R m then (X ⟨x, h⟩).1 else 1
          change fn (g.1 * s.1) = fn g.1 * (X ⟨s.1, hs⟩).1
          dsimp only [fn]; rw [dif_pos (mul_mem hg hs), dif_pos hg]
          exact congrArg Subtype.val (X.map_mul ⟨g.1, hg⟩ ⟨s.1, hs⟩)),
      b (C m) (C n) x.2.2
      (N m) (N n) (fun _ => rfl) f (fun ⟨_, h, i, _⟩ => let ⟨g, o⟩ := A ⟨h, i⟩; ⟨⟨_, g.1, g.2, rfl⟩,
      by rwa [k g, o]⟩) (fun z => by
        dsimp only [K, C]; rw [← color_pullback_sum m fun c => z (f c), ← color_pullback_sum n z]
        exact (congrArg _ (finsum_congr fun g => congrArg z (k g))).trans (y fun h => z (N n (Y n)
          h.1))) (fun s _ => funext fun u => congrArg _ (l ⟨s.1, V.2.2.1 s.2⟩ u))⟩
  have P {n} (h : 2 ≤ n) (q : Bool) :
      (((n / 2 + 1 : ℕ) : ℝ) * Z q false (n + 2) ≤ (n / 2 : ℕ) * Z q false n) ∧
      ((n / 2 + 1 : ℕ) : ℝ) * Z q true (n + 2) ≤ (n / 2 : ℕ) * Z q true n := by
    have ht : (((n + 2) / 2 : ℕ) : ℝ) * Z q false (n + 2) ≤ (n / 2 : ℕ) * Z q false n ∧
        (((n + 2) / 2 : ℕ) : ℝ) * Z q true (n + 2) ≤ (n / 2 : ℕ) * Z q true n :=
      t h (Or.inl rfl) q
    rwa [show (n + 2) / 2 = n / 2 + 1 by omega] at ht
  have Q {d} (e : 1 ≤ d) q : Z q false (2 * d + 1) ≤ Z q false (2 * d) ∧ Z q true (2 * d + 1) ≤ Z q
      true (2 * d) := by
    have h := t (n := 2 * d) (by omega) (Or.inr ⟨rfl, d, by ring1⟩) q
    have p : (0 : ℝ) < d := by exact_mod_cast e
    simp only [show (2 * d + 1) / 2 = d by omega, show 2 * d / 2 = d by omega] at h
    exact ⟨le_of_mul_le_mul_left h.1 p, le_of_mul_le_mul_left h.2 p⟩
  have S (q c b : Bool) := by
    let D d := if b then 2 * d + 1 else 2 * d
    let u (k : ℕ) : ℝ := (2 * (k + 1) : ℕ) * Z q c (D (k + 1))
    have m k : 2 ≤ D (k + 1) ∧ D (k + 1) / 2 = k + 1 ∧ D (k + 1) + 2 = D (k + 2) := by
      dsimp only [D]; split_ifs <;> omega
    have B : BddBelow (Set.range u) := ⟨0, by
      rintro _ ⟨k, rfl⟩; have p := j (D (k + 1)) (m k).1
      refine mul_nonneg (by positivity) ((?_ : 0 ≤ Z q false _).trans (by
        cases c; exacts [le_rfl, (c5_l (m k).1 false q).1]))
      cases q; exacts [(by positivity : (0 : ℝ) ≤ _).trans p.1.1,
        (by positivity : (0 : ℝ) ≤ _).trans p.2.1.1]⟩
    have v := (tendsto_add_atTop_iff_nat (f := fun d => ((2 * d : ℕ) : ℝ) * Z q c (D d)) 1).mp
      (tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k => by
        have h := P (m k).1 q; rw [(m k).2.1, (m k).2.2] at h; push_cast at h ⊢
        cases c <;> linarith [h.1, h.2]) B)
    have w : u 0 ≤ if b then if q then 1 / 3 else 2 / 9 else 2 / 3 := by
      refine (mul_le_mul_of_nonneg_left (by cases c; exacts [(c5_l (m 0).1 false q).1, le_rfl] :
        _ ≤ Z q true (D 1)) (by positivity)).trans ?_
      cases b
      · have h := (c5_u (by omega : 2 ≤ 2) q).2.2
        simp only [D, Z, F, false_eq_true, ite_false, ite_true]
        cases q <;> norm_num at h ⊢ <;> linarith
      · have h := (c5_u (by omega : 2 ≤ 3) q).1 ⟨1, rfl⟩
        simp only [D, Z, F, ite_true]
        cases q <;> norm_num at h ⊢ <;> linarith
    have h1f : Tendsto (fun d : ℕ => (1 : ℝ) + 2⁻¹ * (d : ℝ)⁻¹) atTop (nhds 1) := by
      simpa only [Function.comp_def, mul_zero, add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2⁻¹ : ℝ))
    have hmv : Tendsto
        (fun d : ℕ => ((1 : ℝ) + 2⁻¹ * (d : ℝ)⁻¹) * (((2 * d : ℕ) : ℝ) * Z q c (D d)))
        atTop (nhds (⨅ k, u k)) := (one_mul (⨅ k, u k)) ▸ h1f.mul v
    have x : Tendsto (fun d => ((2 * d + 1 : ℕ) : ℝ) * Z q c (D d)) atTop (nhds (⨅ k, u k)) :=
      hmv.congr'
        (eventually_atTop.mpr ⟨1, fun d _ => by
          let g := Z q c (D d); push_cast; rw [show (1 + 2⁻¹ * (d : ℝ)⁻¹) * (2 * d * g) = (2 * d +
            2⁻¹ * 2 * ((d : ℝ)⁻¹ * d)) * g by ring1, inv_mul_cancel₀ two_ne_zero,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]⟩)
    exact (⟨⨅ k, u k, (ciInf_le B 0).trans w, v, x⟩ :
      ∃ L : ℝ, L ≤ (if b then if q then 1 / 3 else 2 / 9 else 2 / 3) ∧
        Tendsto (fun d : ℕ => ((2 * d : ℕ) : ℝ) * Z q c (D d)) atTop (nhds L) ∧
        Tendsto (fun d : ℕ => ((2 * d + 1 : ℕ) : ℝ) * Z q c (D d)) atTop (nhds L))
  have M {a b : ℕ → ℝ} {A B : ℝ} (k : ℕ → ℕ) (x : Tendsto (fun d => (k d : ℝ) * a d) _ (nhds A)) (y
    : Tendsto (fun d => (k d : ℝ) * b d) _ (nhds B)) (h : ∀ d, 1 ≤ d → a d ≤ b d) : A ≤ B :=
      le_of_tendsto_of_tendsto x y
    (eventually_atTop.mpr ⟨1, fun d e => mul_le_mul_of_nonneg_left (h d e) (by positivity)⟩)
  have W (q : Bool) : ∃ o e c a : ℝ,
      (if q then (1 : ℝ) / 1656 else 1 / 2484) ≤ o ∧ o ≤ e ∧ e ≤ 2 / 3 ∧
      o ≤ (if q then (1 : ℝ) / 3 else 2 / 9) ∧ o ≤ c ∧ e ≤ a ∧ c ≤ a ∧ a ≤ 2 / 3 ∧
      c ≤ (if q then (1 : ℝ) / 3 else 2 / 9) ∧
      Tendsto (fun d : ℕ => ((2 * d : ℕ) : ℝ) * Z q false (2 * d)) atTop (nhds e) ∧
      Tendsto (fun d : ℕ => ((2 * d + 1 : ℕ) : ℝ) * Z q false (2 * d + 1)) atTop (nhds o) ∧
      Tendsto (fun d : ℕ => ((2 * d : ℕ) : ℝ) * Z q true (2 * d)) atTop (nhds a) ∧
      Tendsto (fun d : ℕ => ((2 * d + 1 : ℕ) : ℝ) * Z q true (2 * d + 1)) atTop (nhds c) := by
    rcases S q false false with ⟨e, x, f, _⟩
    rcases S q false true with ⟨o, y, g, k⟩
    rcases S q true false with ⟨a, b, l, _⟩
    rcases S q true true with ⟨c, h, r, t⟩
    refine ⟨o, e, c, a, ge_of_tendsto k (eventually_atTop.mpr ⟨1, fun d _ => ?_⟩),
      M _ g f fun _ d => (Q d q).1, x, y,
      M _ k t fun _ _ => (c5_l (by simp; omega) false q).1,
      M _ f l fun _ _ => (c5_l (by simp; omega) false q).1,
      M _ r l fun _ d => (Q d q).2, b, h, f, k, l, t⟩
    have p : (0 : ℝ) < (2 * d + 1 : ℕ) := by positivity
    have u := j (2 * d + 1) (by omega)
    cases q <;> [have v := u.1.1; have v := u.2.1.1] <;>
      simp only [ite_true, false_eq_true, ite_false] <;>
      exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_left v p.le)
  exact ⟨fun _ h => ⟨(P h false).1, (P h false).2, P h true⟩, fun _ h => ⟨(Q h false).1, (Q h
    false).2, Q h true⟩, W false, W true⟩

/-- Exact lower-spectrum dichotomy across all `n >= 2`: the smallest eigenvalue of the normalized
walk equals `-1 / 3` identically in the slice and wide half-turn metrics (so the lower spectral gap
`2 / 3` never closes) and `-1` identically in the slice and wide quarter-turn metrics, on both
`RubikGroup n` and `ColorConfigs n`. -/
theorem lower_spectrum_dichotomy (n : ℕ) (hn : 2 ≤ n) :
    cayleyMinEigenvalue n (RubikGroup n) (singmasterGens n) = -1 / 3 ∧
    colorMinEigenvalue n (singmasterGens n) = -1 / 3 ∧
    cayleyMinEigenvalue n (RubikGroup n) (wideGens n) = -1 / 3 ∧
    colorMinEigenvalue n (wideGens n) = -1 / 3 ∧
    cayleyMinEigenvalue n (RubikGroup n) (sliceQuarterGens n) = -1 ∧
    colorMinEigenvalue n (sliceQuarterGens n) = -1 ∧
    cayleyMinEigenvalue n (RubikGroup n) (wideQuarterGens n) = -1 ∧
    colorMinEigenvalue n (wideQuarterGens n) = -1 := open Finset Equiv Fintype in by
  classical
  let G := RubikGroup n; let C := ColorConfigs n; let I := solvedColoring n; let A := colorStep n
  let D := color_pullback_sum n; let E := cayleyMinEigenvalue n; let H := colorMinEigenvalue n
  let K := @Nat.card; have i := card_rubik_color_ge_two hn
  have R {α β} [Finite α] [Finite β] (f : α → β → ℝ) : (∑ᶠ a, ∑ᶠ b, f a b) = ∑ᶠ b, ∑ᶠ a, f a b :=
    by cases nonempty_fintype α; cases nonempty_fintype β
       simpa only [finsum_eq_sum_of_fintype] using sum_comm
  have T {α} [Finite α] (f : α → ℝ) a (h : f a ≠ 0) : 0 < (K α : ℝ)⁻¹ * ∑ᶠ x, f x ^ 2 := by
    cases nonempty_fintype α; have : 0 < card α := card_pos_iff.mpr ⟨a⟩
    rw [show K α = _ from Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
    exact mul_pos (by positivity) (sum_pos' (fun _ _ => sq_nonneg _) ⟨a, mem_univ _,
      sq_pos_of_ne_zero h⟩)
  have J a t d : sliceTurn n a (depthSlice n t d) ∈ G := by rw [c5_q]; apply qtmMove_mem_rubik
  have L a r d : parVec hn ⟨_, J a r d⟩ = fun t => if t = r then true else false := by
    simpa only [c5_q a r d] using parVec_qtm hn r (encLoc a d false)
  let s (w : Bool) : G →* ℝ := ⟨⟨fun g => ∏ r ∈ if w then ({⟨0, by omega⟩} : Finset _) else univ, if
    parVec hn g r then -1 else 1, by simp [parVec_one]⟩, fun x y => by
      rw [← prod_mul_distrib]; exact prod_congr rfl fun r _ => by
        rw [parVec_mul]; cases parVec hn x r <;> cases parVec hn y r <;> norm_num [xor]⟩
  have M w x : s w x ^ 2 = 1 := by
    change (∏ r ∈ _, _) ^ 2 = 1; rw [← prod_pow]
    exact prod_eq_one fun _ _ => by split_ifs <;> norm_num
  have B w r a d : ∃ u : c5_v n w r a d ∈ G, s w ⟨_, u⟩ = -1 := by
    have v b (g : G) : s b g = ∏ t ∈ if b then {⟨0, by omega⟩} else univ, if parVec hn g t then -1
      else 1 := rfl
    cases w
    · exact ⟨J a r d, by
        rw [show (⟨c5_v n false r a d, _⟩ : G) = ⟨_, J a r d⟩ from rfl, v, if_neg nofun,
          prod_eq_single r (fun t _ h => by rw [congrFun (L a r d) t, if_neg h, if_neg nofun])
          (by simp), congrFun (L a r d) r, if_pos rfl, if_pos rfl]⟩
    have Y k (o : k ≤ n / 2) : ∃ u : wideTurn n a d k ∈ G, s true ⟨_, u⟩ = if k = 0 then 1 else -1
        := by
      induction k with
      | zero => exact ⟨(wideTurn_zero n a d).symm ▸ one_mem _, by
          rw [if_pos rfl, ← (s true).map_one]
          exact congrArg (s true) (Subtype.ext (wideTurn_zero n a d))⟩
      | succ k f =>
        rcases f (by omega) with ⟨p, q⟩; have x := wideTurn_succ a d (n := n) ⟨k, o⟩
        exact ⟨x ▸ mul_mem p (J a _ d), by
          refine (congrArg (s true) (Subtype.ext x : _ = ⟨_, p⟩ * ⟨_, J _ _ _⟩)).trans ?_
          rw [map_mul, q, v]; cases k <;> simp [L, Fin.ext_iff]⟩
    simpa only [c5_v, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] using Y (r.1
      + 1) r.2
  let F w c : ℝ := if h : c ∈ C then s w ⟨h.choose, h.choose_spec.1⟩ else 0
  have V w (g : G) : F w (A I g.1) = s w g := by
    have m : A I g.1 ∈ C := ⟨g.1, g.2, rfl⟩; let z : G := ⟨m.choose, m.choose_spec.1⟩
    have x : s w (z * g⁻¹) = 1 := by
      change ∏ t ∈ _, _ = 1; simp [isCenterElem_parVec hn ((colorStab_iff hn (z * g⁻¹)).mp (funext
        fun u => by simpa [A, colorStep] using congrFun m.choose_spec.2 (g.1⁻¹ u))).choose]
    dsimp only [F]; rw [dif_pos m]; exact (congrArg (s w) (inv_mul_cancel_right z g).symm).trans
      (by rw [map_mul, x, one_mul])
  have Z (w q : Bool) v (k : v = if q then (-1 : ℝ) else -1 / 3) : E G (c5_g n w q) = v ∧ H (c5_g n
      w q) = v := by
    let S := c5_g n w q; have p := c5_c hn w q; have : 0 < K G ∧ 0 < K C ∧ 0 < K S :=
      ⟨lt_of_lt_of_le (by omega) i.1, lt_of_lt_of_le (by omega) i.2.2, p.2.1⟩
    have P (f : Perm (Sticker n) → ℝ) : v * ((K G : ℝ)⁻¹ * ∑ᶠ g : G, f g.1 ^ 2) ≤ (K G : ℝ)⁻¹ * ((K
        S : ℝ)⁻¹ * ∑ᶠ s : S, ∑ᶠ g : G, f g.1 * f (g.1 * s.1)) := by
      suffices h : v * K S * (∑ᶠ g : G, f g.1 ^ 2) ≤ ∑ᶠ s : S, ∑ᶠ g : G, f g.1 * f (g.1 * s.1) by
        have := p.2.1; refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left h
          (by positivity : 0 ≤ ((K G : ℝ) * K S)⁻¹)).trans_eq (by rw [mul_inv]; ring1))
        rw [mul_inv, show v * ((K G : ℝ)⁻¹ * _) = v * ((K S : ℝ)⁻¹ * K S) * ((K G : ℝ)⁻¹ * _) by
          rw [inv_mul_cancel₀ (by positivity), mul_one]]; ring1
      subst k; have U := c5_p fun g : G => f g.1; cases q
      · rw [show K S = _ from p.1, c5_s hn w false fun u => ∑ᶠ g : G, f g.1 * f (g.1 * u)]
        have x := sum_le_sum fun r (_ : r ∈ univ) => sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum
          fun d (_ : d ∈ univ) => U.2 ⟨_, (B w r a d).1⟩ (Subtype.ext
          (by cases w <;> [apply sliceTurn_pow_four; apply wideTurn_pow_four]))
        simp only [sum_const, card_univ, Fintype.card_fin, card_bool, nsmul_eq_mul] at x
        exact (by simp only [Bool.false_eq_true, ite_false]; push_cast; ring1 :
          _ = (n / 2 : ℕ) * (3 * (2 * -(∑ᶠ g : G, f g.1 ^ 2)))).trans_le x
      · cases nonempty_fintype S
        have x := sum_le_sum fun (s : S) (_ : s ∈ univ) => U.1 ⟨s.1, p.2.2.1 s.2⟩
        simp only [sum_const, card_univ, nsmul_eq_mul] at x
        rw [if_pos rfl, show K S = card S from Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype
          fun s : S => _]
        exact (by ring1 : _ = (card S : ℝ) * -(∑ᶠ g : G, f g.1 ^ 2)).trans_le x
    have W : v ≤ E G S := le_csInf ⟨_, fun _ => 1, ⟨1, one_ne_zero⟩, rfl⟩ fun _ ⟨f, ⟨g, h⟩, e⟩ => e
      ▸ (le_div_iff₀ (T (fun g : G => f g.1) g h)).mpr (by
        simp only [cayleyAdjOp, mul_left_comm (f _), c5_f (f _)]; rw [← c5_f, R]; exact P f)
    have X : H S ≤ v := le_trans (csInf_le ⟨v, fun _ ⟨Q, ⟨c, h⟩, e⟩ => e ▸ (le_div_iff₀ (T (fun c :
      C => Q c.1) c h)).mpr (by
        dsimp only [C, G] at *; rw [← D fun c => Q c ^ 2, mul_inv, mul_comm (K (ColorConfigs n) :
          ℝ)⁻¹, mul_assoc, ← D fun c => ∑ᶠ s : S, Q c * Q (A c s.1), mul_left_comm (K S : ℝ)⁻¹, R];
          exact P fun g => Q (A I g))⟩ ⟨F w, ⟨⟨_, 1, one_mem _, rfl⟩, fun h => one_ne_zero ((map_one
      (s w)).symm.trans ((V w 1).symm.trans h))⟩, rfl⟩) (le_of_eq (by
        have N (c : C) : ∑ᶠ s : S, F w c.1 * F w (A c.1 s.1) = v * K S := by
          rcases c with ⟨_, g, o, rfl⟩
          rw [k, show K S = _ from p.1, c5_s hn w q fun u => F w _ * F w (A _ u)]
          have j r a d e : F w (A I g) * F w (A (A I g) (c5_v n w r a d ^ e)) = (-1) ^ e := by
            rcases B w r a d with ⟨u, b⟩
            have hae : A (A I g) (c5_v n w r a d ^ e) =
              A I ((⟨g, o⟩ * (⟨c5_v n w r a d, u⟩ : G) ^ e).1) := rfl
            rw [V w ⟨g, o⟩, hae, V w _, map_mul, ← mul_assoc, ← sq, M, one_mul, map_pow, b]
          have hse : (∑ e ∈ c5_e q, (-1 : ℝ) ^ e) = if q then -2 else -1 := by
            cases q <;> simp [c5_e] <;> norm_num
          dsimp only [A, I] at j ⊢
          simp_rw [j, hse]; cases q <;> simp [sum_const, Fintype.card_fin] <;> ring1
        have O (c : C) : F w c.1 ^ 2 = 1 := by rcases c with ⟨_, g, o, rfl⟩; rw [V w ⟨g, o⟩, M]
        have a : (K C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr this.2.1.ne'
        have b : (K S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.1.ne'
        dsimp only [C, A, K] at N O a b; cases nonempty_fintype (ColorConfigs n)
        rw [colorSecondMoment, finsum_congr N, finsum_congr O]; simp only [finsum_eq_sum_of_fintype,
          sum_const, card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one, mul_inv,
          inv_mul_cancel₀ a, div_one]
        rw [mul_comm _ (Nat.card S : ℝ)⁻¹, mul_assoc, inv_mul_cancel_left₀ a, mul_comm v,
          inv_mul_cancel_left₀ b]))
    have t := (c5_l hn w q).2.1; exact ⟨le_antisymm (t.trans X) W, le_antisymm X (W.trans t)⟩
  have g w q := Z w q _ rfl
  exact ⟨(g false false).1, (g false false).2, (g true false).1, (g true false).2, (g false true).1,
    (g false true).2, g true true⟩
private def c5_t (i : Fin 24) : Fin 24 := ⟨match i.1 / 4 with
    | 0 | 5 => i.1 / 2 * 2 + 1 - i.1 % 2 | 2 | 3 => i.1 / 4 * 4 + (i.1 + 2) % 4 | _ => i.1,
    by split <;> omega⟩
private def c5_k : Bool := let t := List.finRange 24; let u := symOrbStep 0; (t.all fun i => c5_t
  (c5_t i) == i) &&
  (List.finRange 3).all fun a =>
    let f d o (_ : o ≤ 24) := let m := encLoc a d false; t.all fun i =>
    u ⟨o + (rhoZLoc m).1, by have := (rhoZLoc m).2; omega⟩ (c5_t i) == c5_t (u ⟨o + m.1,
  by have := m.2; omega⟩ i); f false 12 (by omega) && f false 24 (by omega) && f true 12 (by omega)
    && f true 24 (by omega)
private lemma c5_ks : (∀ i, c5_t (c5_t i) = i) ∧
    ∀ (a : Fin 3) (d : Bool) (o : ℕ) (ho : o = 12 ∨ o = 24) (i : Fin 24),
      let m := encLoc a d false
      symOrbStep 0 ⟨o + (rhoZLoc m).1, by
        rcases ho with rfl | rfl <;> have := (rhoZLoc m).2 <;> omega⟩ (c5_t i) =
      c5_t (symOrbStep 0 ⟨o + m.1, by
        rcases ho with rfl | rfl <;> have := m.2 <;> omega⟩ i) := by
  have c : c5_k=true :=
    Bool.and_eq_true_iff.mpr ⟨rfl, List.all_eq_true.mpr fun a _ => by fin_cases a <;> rfl⟩
  simp only [c5_k, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at c
  exact ⟨c.1, fun a d o ho i => by rcases ho with rfl | rfl <;> cases d <;> simp [c.2 a]⟩
private lemma c5_f24 :
    ∃ V W0 Z : ℕ, (W0 * Z = V ∧ 2 ≤ V ∧ 2 ≤ Z) ∧ V = Nat.factorial 24 / 2 ∧
      W0 = 24 ^ 6 / 2 ∧ Z = Nat.factorial 24 / Nat.factorial 4 ^ 6 ∧ 0 < W0 :=
  ⟨_, _, _, by norm_num [Nat.factorial], rfl, rfl, rfl, by norm_num⟩
private lemma c5_lb {n : ℕ} (h : 2 ≤ n) (q : Bool) :
    1 / ((if q then 657000 else 1000000 : ℝ) * n ^ 3) ≤
      cayleyLogSobolev n (RubikGroup n) (c5_g n false q) :=
  open Finset Real Equiv Subgroup Bool in by
  classical
  let R:=RubikGroup;let N := @Nat.card
  let S:=c5_g n false q;have O:=c5_c h false q;have H:=Set.toFinite S
  have G:=Set.toFinite (R n : Set (Perm (Sticker n)));let U:=G.toFinset
  have z (u : _ → ℝ) : (∑ᶠ g : R n,u g.1) = ∑ g ∈ U,u g:=finsum_finite_eq_sum G u
  have w : Nat.card (R n) = U.card:=natCard_finite_eq G
  have a : 2 ≤ U.card:=w ▸ (card_rubik_color_ge_two h).1;have : 0 < U.card:=by omega
  have : 0 < N S:=O.2.1;have i : (1 : Perm (Sticker n)) ∈ U:=G.mem_toFinset.mpr (one_mem _)
  let u (g : Perm (Sticker n)) : ℝ := if g = 1 then 1 else 0;refine le_csInf ⟨_,u,by
    rw [cayleyEntropy,cayleySecondMoment,w,z fun g => u g ^ 2,z fun g => u g ^ 2 * log (u g ^
      2 / _)]
    simp only [u,ite_pow,one_pow,zero_pow two_ne_zero,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq', i,ite_true,mul_one,one_div,inv_inv]
    exact mul_pos (by positivity) (log_pos (by exact_mod_cast a : (1 : ℝ) < U.card)),rfl⟩
    fun _ ⟨f,p,e⟩ => ?_
  have c : qtmUnnormDir n U f / U.card ≤ N S * cayleyDirichlet n (R n) S f:=by
    rw [cayleyDirichlet,w,finsum_finite_eq_sum H fun u => ∑ᶠ g : R n,(f g.1 - f (g.1 * u)) ^ 2,
      div_le_iff₀ (by positivity),sum_congr rfl fun s _ => z fun g => (f g - f (g * s)) ^ 2]
    refine (qtm_le_unnorm_dir h H (by cases q;exacts [sliceQuarterGens_sub_singmaster n,
      Set.Subset.rfl]) (Gf:=U) f).trans_eq (by
        have hSn : (Nat.card S : ℝ) ≠ 0:=by positivity
        dsimp only [N,edgeSqSum];simp only [mul_inv];field_simp [hSn])
  have d : 438000 * ((n / 2 : ℕ) : ℝ) ^ 2 * N S ≤ (if q then 657000 else 1000000) * n ^ 3:=by
    have:=pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * (n / 2) ≤ n) :
      2 * ((n / 2 : ℕ) : ℝ) ≤ n) 3
    rw [show N S = _ from O.1];cases q <;> simp only [ite_true,false_eq_true,ite_false]
      <;> push_cast <;> nlinarith [sq_nonneg ((n / 2 : ℕ) : ℝ)]
  rw [e,div_le_div_iff₀ (by cases q <;> positivity) p,one_mul,mul_comm,show cayleyEntropy n (R
    n) f = cosetEnt U f 1 by
      simp only [cayleyEntropy,cosetEnt,cayleySecondMoment,w,one_mul]
      rw [z fun g => f g ^ 2,z fun g => f g ^ 2 * log (f g ^ 2 / _)]]
  exact (((rubik_chain_main h).2.2 U (fun _ => G.mem_toFinset) f).2.trans
    (mul_le_mul_of_nonneg_left c (by positivity))).trans (by
      rw [← mul_assoc];exact mul_le_mul_of_nonneg_right d (mul_nonneg (by positivity) (c5_n fun _
        => c5_n fun _ => sq_nonneg _)))
private lemma c5_lu {n : ℕ} (hn : 6 ≤ n) (q : Bool) (A : Set (Equiv.Perm (Sticker n))) {M : ℕ}
    (c : 2 ≤ M) (x : ∃ g : RubikGroup n, g.1 ∈ A)
    (y : Nat.card {g : RubikGroup n // g.1 ∈ A} *
      M ^ ((n / 2 - 1) * (n / 2 - 2) / 2) ≤ Nat.card (RubikGroup n))
    (E : ∀ (g : RubikGroup n) a r Y, 1 ≤ r.1 → g.1 ∈ A →
      g.1 * sliceTurn n a (depthSlice n r Y) ∈ A) :
    let d := n / 2
    let B := 2 / ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.log (M : ℝ))
    cayleyLogSobolev n (RubikGroup n) (c5_g n false q) ≤ B ∧
    ∀ U : Set (Sticker n → Fin 6), A = {g | colorStep n (solvedColoring n) g ∈ U} →
      colorLogSobolev n (c5_g n false q) ≤ B :=
  open Finset Real Equiv Fintype Bool in by
  intro d B; classical
  have v : 2 ≤ n := by omega
  let G := RubikGroup n; let N := @Nat.card; let P := (d - 1) * (d - 2) / 2
  let U a r Y := sliceTurn n a (depthSlice n r Y)
  let R := color_pullback_sum n; let C := colorStep n; let L := solvedColoring n
  have l a r Y : U a r Y ∈ G := by dsimp only [U]; rw [c5_q]; apply qtmMove_mem_rubik
  have e : 2 * (P : ℝ) = ((d : ℝ) - 1) * (d - 2) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul]; dsimp only [P]
    rw [Nat.mul_div_cancel' ((show d - 1 - 1 = d - 2 by omega) ▸
      (Nat.even_mul_pred_self (d - 1)).two_dvd),
      Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
  have : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
  have : 0 < N G := lt_of_lt_of_le (by omega) (card_rubik_color_ge_two v).1
  have : (0 : ℝ) < P := by nlinarith
  let S := c5_g n false q; let z := N {g : G // g.1 ∈ A}; let t := log M
  let u := cayleyEntropy n G; have O := c5_c v false q; let p := (z : ℝ) / N G
  let f g : ℝ := if g ∈ A then 1 else 0; have : 0 < t := log_pos (by exact_mod_cast c)
  have : 0 < z := let ⟨g, h⟩ := x; Nat.card_pos_iff.mpr ⟨⟨⟨g, h⟩⟩, inferInstance⟩
  have b : p * (P * t) ≤ u f := by
    have hsm : cayleySecondMoment n G f = p := by
      have hsq : (∑ᶠ g : G, f g.1 ^ 2) = (z : ℝ) := by
        simpa only [f, ite_pow, one_pow, zero_pow two_ne_zero, mul_one] using
          c5_i (fun g : G => g.1 ∈ A) 1
      rw [cayleySecondMoment, hsq]; dsimp only [p, N]; rw [div_eq_inv_mul]
    have hfg (g : G) : f g.1 ^ 2 * log (f g.1 ^ 2 / p) = if g.1 ∈ A then log p⁻¹ else 0 := by
      by_cases h : g.1 ∈ A <;> simp [f, h]
    dsimp only [u]; rw [cayleyEntropy, hsm, finsum_congr hfg,
      c5_i (fun g : G => g.1 ∈ A) (log p⁻¹)]
    have hzp : (0 : ℝ) < z := Nat.cast_pos.mpr ‹0 < z›
    have hGp : (0 : ℝ) < N G := Nat.cast_pos.mpr ‹0 < N G›
    have hle : (M : ℝ) ^ P ≤ (N G : ℝ) / z :=
      (le_div_iff₀ hzp).mpr (by exact_mod_cast (mul_comm (M ^ P) z).trans_le y)
    have hmp : (0 : ℝ) < (M : ℝ) ^ P := pow_pos (by exact_mod_cast (by omega : 0 < M)) P
    change (N G : ℝ)⁻¹ * ((z : ℝ) * log p⁻¹) ≥ p * (P * log M)
    rw [← mul_assoc, ← div_eq_inv_mul, show (z : ℝ) / N G = p from rfl,
      show p⁻¹ = (N G : ℝ) / z from inv_div (z : ℝ) (N G : ℝ), ← log_pow]
    exact mul_le_mul_of_nonneg_left (log_le_log hmp hle) (div_nonneg hzp.le hGp.le)
  have k : 0 < u f := lt_of_lt_of_le (by positivity) b
  have i a r Y (o : 1 ≤ r.1) m : ∀ g : G, g.1 ∈ A → g.1 * U a r Y ^ m ∈ A := by
    induction m with | zero => simp | succ m j =>
      intro g h; rw [pow_succ, ← mul_assoc]
      exact E ⟨_, mul_mem g.2 (pow_mem (l a r Y) m)⟩ a r Y o (j g h)
  have j : cayleyDirichlet n G S f / u f ≤ B := by
    refine (div_le_div₀ (by positivity) (?_ : _ ≤ p / d) (by positivity) b).trans_eq (by
      have hp : 0 < p := by positivity
      have ht : 0 < t := ‹0 < t›
      have hd0 : (0 : ℝ) < d := by linarith
      have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
      dsimp only [B, t] at ht ⊢; field_simp; linarith [e])
    cases nonempty_fintype G; dsimp only [S]
    rw [cayleyDirichlet, show Nat.card (c5_g n false q) = _ from O.1,
      c5_s v false q fun s => ∑ᶠ g : G, (f g.1 - f (g.1 * s)) ^ 2]
    simp only [c5_v, false_eq_true, ite_false, finsum_eq_sum_of_fintype]
    rw [sum_eq_single ⟨0, by omega⟩ (fun r _ o => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun Y _ => Finset.sum_eq_zero fun e s => Finset.sum_eq_zero fun g _ => by
        have Q : 1 ≤ r.1 := Nat.pos_of_ne_zero fun h => o (Fin.ext h); have b := c5_b s
        have heq : g.1 * sliceTurn n a (depthSlice n r Y) ^ e ∈ A ↔ g.1 ∈ A :=
          ⟨fun m => by
             simpa [U, mul_assoc, ← pow_add, show e + (4 - e) = 4 by omega, sliceTurn_pow_four]
               using i a r Y Q (4 - e) ⟨_, mul_mem g.2 (c5_m a r Y b.1 b.2)⟩ m, i a r Y Q e g⟩
        simp [f, heq]) (by simp)]
    have m s (o : s ∈ G) : (∑ g : G, (f g.1 - f (g.1 * s)) ^ 2) ≤ 2 * z :=
      (Finset.sum_le_sum fun (g : G) _ =>
        (by dsimp only [f]; split_ifs <;> norm_num : _ ≤ f g.1 + f (g.1 * s))).trans (by
          rw [sum_add_distrib, show (∑ g : G, f (g.1 * s)) = ∑ g : G, f g.1 from
              Equiv.sum_comp (Equiv.mulRight (⟨s, o⟩ : G)) fun g : G => f g.1,
            ← finsum_eq_sum_of_fintype, c5_i (fun g : G => g.1 ∈ A) 1]; linarith)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun e s =>
        m _ (c5_m a _ Y (c5_b s).1 (c5_b s).2)) (by positivity)).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_fin, card_bool, show (c5_e q).card = if q then 2
      else 3 by cases q <;> rfl, nsmul_eq_mul, p]
    have : (0 : ℝ) < d := by linarith
    dsimp only [N]; rw [show n / 2 = d from rfl]
    cases q <;> simp only [ite_true, false_eq_true, ite_false] <;> push_cast <;> field_simp <;>
      norm_num
  have r {τ} (X : Set τ) [Finite X] (o : τ → _ → τ) (E0 : (τ → ℝ) → ℝ) : BddBelow {r : ℝ | ∃ h,
    0 < E0 h ∧ r = ((2 : ℝ) * N S * N X)⁻¹ * (∑ᶠ s : S, ∑ᶠ x : X, (h x.1 - h (o x.1 s.1)) ^ 2) /
      E0 h} := ⟨0, fun _ ⟨_, h, e⟩ => e ▸ div_nonneg (mul_nonneg
      (inv_nonneg.mpr (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))) (c5_n fun _ => c5_n fun _ => sq_nonneg _)) h.le⟩
  refine ⟨(csInf_le (r _ _ _) ⟨f, k, rfl⟩).trans j, fun U h => ?_⟩
  subst h; let F c : ℝ := if c ∈ U then 1 else 0
  have s : colorEntropy n F = u f := by
    have hfF (x : Perm (Sticker n)) : f x = F (colorStep n (solvedColoring n) x) := rfl
    have hsmF : colorSecondMoment n F = cayleySecondMoment n (RubikGroup n) f := by
      rw [colorSecondMoment, cayleySecondMoment, ← R fun c => F c ^ 2]
      exact congrArg ((Nat.card (RubikGroup n) : ℝ)⁻¹ * ·) (finsum_congr fun g => by rw [hfF])
    dsimp only [u, G]; rw [colorEntropy, cayleyEntropy, hsmF,
      ← R fun c => F c ^ 2 * log (F c ^ 2 / cayleySecondMoment n (RubikGroup n) f)]
    exact congrArg ((Nat.card (RubikGroup n) : ℝ)⁻¹ * ·) (finsum_congr fun g => by rw [hfF])
  refine (csInf_le (r _ _ _) ⟨F, s.symm ▸ k, rfl⟩).trans ?_
  change colorDirichlet n S F / colorEntropy n F ≤ B
  rwa [s, show colorDirichlet n S F = cayleyDirichlet n G S f by
    have hps (s : S) : (Nat.card (ColorConfigs n) : ℝ)⁻¹ *
        (∑ᶠ c : ColorConfigs n, (F c.1 - F (colorStep n c.1 s.1)) ^ 2) =
        (Nat.card (RubikGroup n) : ℝ)⁻¹ *
        (∑ᶠ g : RubikGroup n, (f g.1 - f (g.1 * s.1)) ^ 2) :=
      (R fun c => (F c - F (colorStep n c s.1)) ^ 2).symm
    dsimp only [G]; rw [colorDirichlet, cayleyDirichlet]
    have hpull (a b c x : ℝ) : (a * b * c)⁻¹ * x = a⁻¹ * b⁻¹ * (c⁻¹ * x) := by
      simp only [mul_inv, mul_assoc]
    rw [hpull, hpull, c5_f (Nat.card (ColorConfigs n) : ℝ)⁻¹, c5_f (Nat.card (RubikGroup n) : ℝ)⁻¹]
    exact congrArg ((2⁻¹ * (Nat.card S : ℝ)⁻¹) * ·) (finsum_congr hps)]
private lemma c5_fc {n : ℕ} (v : 2 ≤ n) (A : Set (Equiv.Perm (Sticker n))) (w M : ℕ)
    (c : w * M = Fintype.card (alternatingGroup (Fin 24)))
    (Q : RubikGroup n → {x : centIdxFinset n // x.1.1 = 1} →
      Equiv.Perm (Fin 24) → Equiv.Perm (Fin 24) → Prop)
    (s : {x : centIdxFinset n // x.1.1 = 1} → {x : centIdxFinset n // x.1.1 ≠ 1})
    (e : ∀ (g : RubikGroup n) (k : {g : RubikGroup n // isCenterElem v g}),
      g.1 * k.1.1 ∈ A → ∀ q, Q g q (centProj v k (s q).1).1 (centProj v k q.1).1)
    (f : ∀ g q (a : alternatingGroup (Fin 24)),
      Nat.card {b : alternatingGroup (Fin 24) // Q g q a.1 b.1} ≤ w)
    (P : ℕ) (j : Fintype.card {x : centIdxFinset n // x.1.1 = 1} = P) :
    Nat.card {g : RubikGroup n // g.1 ∈ A} * M ^ P ≤ Nat.card (RubikGroup n) :=
  open Finset Equiv Fintype in by
  classical
  let G:=RubikGroup n;let W:=alternatingGroup (Fin 24)
  let I:={x : centIdxFinset n // x.1.1 = 1};let J:={x : centIdxFinset n // x.1.1 ≠ 1}
  let K:={g : G // isCenterElem v g};let y:=centProj v;have O:=centProj_bij v
  have p (g : G) : card {k : K // g.1 * k.1.1 ∈ A} * M ^ P ≤ card K:=by
    cases nonempty_fintype (J → W);cases nonempty_fintype (I → W)
    let φ : {k : K // g.1 * k.1.1 ∈ A} →
        Σ u : J → W,{u0 : I → W // ∀ q : I,Q g q (u (s q)).1 (u0 q).1} :=
      fun k => ⟨fun r => y k.1 r.1,⟨fun q => y k.1 q.1,e g k.1 k.2⟩⟩
    have hφ : Function.Injective φ := fun k₁ k₂ h => Subtype.ext (O.1 (funext fun z => by
      by_cases b : z.1.1 = 1
      · have h12 : ∀ {u₁ u₂ : J → W}
            {v₁ : {u0 : I → W // ∀ q : I,Q g q (u₁ (s q)).1 (u0 q).1}}
            {v₂ : {u0 : I → W // ∀ q : I,Q g q (u₂ (s q)).1 (u0 q).1}},
            u₁ = u₂ → HEq v₁ v₂ → v₁.1 ⟨z,b⟩ = v₂.1 ⟨z,b⟩:=by
          rintro _ _ _ _ rfl hv;cases hv;rfl
        exact h12 (Sigma.mk.inj h).1 (Sigma.mk.inj h).2
      · exact congrFun (Sigma.mk.inj h).1 (⟨z,b⟩ : J)))
    have hfib (u : J → W) :
        card {u0 : I → W // ∀ q : I,Q g q (u (s q)).1 (u0 q).1} ≤ w ^ P:=by
      have hpr (S0 : Finset I) :
          (∏ q ∈ S0,(univ.filter fun b : W => Q g q (u (s q)).1 b.1).card) ≤ ∏ _ ∈ S0,w :=
        Finset.induction_on S0 (by simp) fun q S0 hq ih => by
          rw [Finset.prod_insert hq,Finset.prod_insert hq, ← Fintype.card_subtype,
            ← Nat.card_eq_fintype_card]
          exact Nat.mul_le_mul (f g q (u (s q))) ih
      rw [Fintype.card_subtype,show (univ.filter fun u0 : I → W =>
          ∀ q : I,Q g q (u (s q)).1 (u0 q).1) =
          Fintype.piFinset fun q : I => univ.filter fun b : W => Q g q (u (s q)).1 b.1 from by
        ext u0;simp,Fintype.card_piFinset]
      exact (hpr univ).trans_eq (by rw [prod_const,card_univ,j])
    refine (Nat.mul_le_mul_right _
      ((card_le_of_injective φ hφ).trans (?_ : _ ≤ card (J → W)*w ^ P))).trans_eq ?_
    · rw [Fintype.card_sigma];exact (Finset.sum_le_sum fun u _ => hfib u).trans_eq (by simp)
    · have hcj : card (J → W)=card W ^ card J:=by
        rw [← Nat.card_eq_fintype_card,Nat.card_fun,Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card]
      rw [hcj,mul_assoc, ← mul_pow,c,card_congr (ofBijective _ O),card_fun,
        ← card_congr (sumCompl fun x : centIdxFinset n => x.1.1=1),card_sum,j,
        pow_add,mul_comm]
  cases nonempty_fintype G;have t:=Finset.sum_le_sum fun g (_ : g ∈ univ) => p g
  simp only [← sum_mul,Fintype.card_subtype,card_filter] at t;rw [sum_comm] at t
  have hrot (k : K) : (∑ g : G,if g.1*k.1.1 ∈ A then (1 : ℕ) else 0) =
      ∑ g : G,if g.1 ∈ A then 1 else 0 :=
    Equiv.sum_comp (Equiv.mulRight k.1) fun g : G => if g.1 ∈ A then 1 else 0
  simp_rw [hrot] at t
  simp only [← card_filter, ← Fintype.card_subtype,sum_const,card_univ,smul_eq_mul,
    ← Nat.card_eq_fintype_card] at t
  have hmul {x y z u : ℕ} (h : x*y*z ≤ u*x) : y*z*x ≤ u*x:=by
    rwa [mul_assoc,mul_comm x] at h
  exact Nat.le_of_mul_le_mul_right (hmul t) (Nat.card_pos_iff.mpr
    ⟨⟨⟨1,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ => map_one _⟩⟩,inferInstance⟩)
private lemma c5_ci (n : ℕ) :
    Fintype.card {x : centIdxFinset n // x.1.1 = 1} = (n / 2 - 1) * (n / 2 - 2) / 2 :=
  open Finset Fintype in by
  let d:=n / 2;let I:={x : centIdxFinset n // x.1.1 = 1}
  have a (q : I) : 1 ≤ q.1.1.2.1.1:=(mem_filter.mp q.1.2).2.1
  have g (q : I) : q.1.1.2.1.1 < q.1.1.2.2.1:=by
    rcases (mem_filter.mp q.1.2).2.2 with ⟨_,h⟩ | ⟨_,h⟩ | ⟨e,_⟩
    exacts [h,h,absurd (q.2.symm.trans e) nofun]
  refine (card_congr (β := {p : Fin (d - 1) × Fin (d - 1) // p.1.1 < p.2.1})
    ⟨fun q => ⟨(⟨q.1.1.2.1.1 - 1,by have:=a q;have:=q.1.1.2.1.2;omega⟩,
      ⟨q.1.1.2.2.1 - 1,by have:=a q;have:=g q;have:=q.1.1.2.2.2;omega⟩),
      Nat.sub_lt_sub_right (a q) (g q)⟩,
     fun p => ⟨⟨(1,⟨p.1.1.1 + 1,by have:=p.1.1.2;omega⟩,
      ⟨p.1.2.1 + 1,by have:=p.1.2.2;omega⟩),mem_filter.mpr ⟨mem_univ _,Nat.le_add_left 1 _,
      Or.inr (Or.inl ⟨rfl,Nat.add_lt_add_right p.2 1⟩)⟩⟩,rfl⟩,
     fun q => Subtype.ext (Subtype.ext (Prod.ext q.2.symm (Prod.ext
      (Fin.ext (Nat.sub_add_cancel (a q)))
      (Fin.ext (Nat.sub_add_cancel ((a q).trans (g q).le)))))),
     fun _ => rfl⟩).trans ?_
  rw [Fintype.card_subtype,card_strict_pairs,show d - 1 - 1 = d - 2 by omega]
private def c5_B : Equiv.Perm (Fin 24) := ⟨c5_t, c5_t, c5_ks.1, c5_ks.1⟩
private lemma c5_km {n : ℕ} (v : 2 ≤ n) (u : Fin 3) (r f w : Fin (n / 2)) (Y : Bool) (z : 1 ≤ r.1)
    (a : 1 ≤ f.1) (g : f.1 < w.1) (hu : sliceTurn n u (depthSlice n r Y) ∈ RubikGroup n)
    (t : Fin 24) :
    let U : RubikGroup n := ⟨sliceTurn n u (depthSlice n r Y), hu⟩
    oblNegHom v f w a g U (c5_B t) = c5_B (symOrbHom v 0 nofun f w a (fun _ => g) U t) := by
  intro U; let X := symOrbHom v 0 nofun f w a fun _ => g
  have i k s : X ⟨_, qtmMove_mem_rubik n r k⟩ s =
      if r=f then symOrbStep 0 ⟨12+k.1, by omega⟩ s
      else if r=w then symOrbStep 0 ⟨24+k.1, by omega⟩ s else s :=
    symOrbEmb_inj v 0 _ f w a _ (by
      rw [← symOrbHom_apply, symOrbEmb_qtm, if_neg (by omega : r.1 ≠ 0)]
      by_cases h1 : r=f
      · simp [h1]
      · rw [if_neg h1, if_neg h1]; by_cases h2 : r=w <;> simp [h2])
  have e : oblNegHom v f w a g U =
      X ⟨_, qtmMove_mem_rubik n r (rhoZLoc (encLoc u Y false))⟩ :=
    congrArg X (Subtype.ext (by dsimp only [U]; rw [c5_q, rhoZ_conj_qtm]))
  dsimp only [c5_B]
  rw [e, show U=⟨_, qtmMove_mem_rubik n r _⟩ from Subtype.ext (c5_q u r Y), i, i]
  by_cases h1 : r=f
  · rw [if_pos h1, if_pos h1]; exact c5_ks.2 u Y 12 (Or.inl rfl) t
  · rw [if_neg h1, if_neg h1]; by_cases h2 : r=w
    · rw [if_pos h2, if_pos h2]; exact c5_ks.2 u Y 24 (Or.inr rfl) t
    · rw [if_neg h2, if_neg h2]
private lemma c5_cp {n : ℕ} (v : 2 ≤ n) (k : {g : RubikGroup n // isCenterElem v g})
    (q : {x : centIdxFinset n // x.1.1 = 1}) (a : 1 ≤ q.1.1.2.1.1) (g : q.1.1.2.1.1 < q.1.1.2.2.1) :
    (centProj v k q.1).1 = oblNegHom v q.1.1.2.1 q.1.1.2.2 a g k.1 ∧
    (centProj v k ⟨(0, q.1.1.2), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, a, Or.inl ⟨rfl, g⟩⟩⟩).1 =
      symOrbHom v 0 nofun q.1.1.2.1 q.1.1.2.2 a (fun _ => g) k.1 :=
  ⟨by unfold centProj; rw [dif_neg (by rw [q.2]; exact nofun), dif_pos q.2],
   by unfold centProj; rw [dif_pos rfl]⟩
private lemma c5_iq {n : ℕ} (q : {x : centIdxFinset n // x.1.1 = 1}) :
    1 ≤ q.1.1.2.1.1 ∧ q.1.1.2.1.1 < q.1.1.2.2.1 :=
  ⟨(Finset.mem_filter.mp q.1.2).2.1, by
    rcases (Finset.mem_filter.mp q.1.2).2.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨e, _⟩
    exacts [h, h, absurd (q.2.symm.trans e) nofun]⟩
private lemma c5_cm :
    (∀ h g : Equiv.Perm (Fin 24),
      Nat.card {b : alternatingGroup (Fin 24) //
        ∀ j, centCol (1, 0, 0) (h (b.1 j)) = centCol (0, 0, 0) (g j)} ≤ 24 ^ 6 / 2) ∧
    ∃ g0 : alternatingGroup (Fin 24),
      ∀ i, centCol (1, 0, 0) (g0.1 i) = centCol (0, 0, 0) (c5_B i) :=
  open Finset Equiv Fintype in by
  have r (g : Perm (Fin 24)) := card_color_match_parity (col₂ := fun i => centCol (0, 0, 0) (g i))
    (centCol_four (1, 0, 0)) fun c =>
      ((Fintype.card_subtype _).symm.trans ((Fintype.card_congr
        (g.subtypeEquiv fun _ => Iff.rfl)).trans (Fintype.card_subtype _))).trans
        (centCol_four (0, 0, 0) c)
  refine ⟨fun h g => ?_, ?_⟩
  · classical rw [Nat.card_eq_fintype_card, ← r g (isOddPerm h), ← card_coe]
    exact card_le_of_injective (fun b => ⟨h * b.1.1, mem_filter.mpr ⟨mem_univ _,
      by rw [isOddPerm_mul, (mem_alt_iff_isOdd_false _).mp b.1.2, Bool.xor_false], b.2⟩⟩)
      fun _ _ e => Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val e)))
  · obtain ⟨g0, a0⟩ := card_pos.mp (by rw [r c5_B false]; norm_num)
    rcases mem_filter.mp a0 with ⟨_, e, c⟩
    exact ⟨⟨g0, (mem_alt_iff_isOdd_false _).mpr e⟩, c⟩
private lemma c5_d0 {n : ℕ} (v : 2 ≤ n) (f w : Fin (n / 2)) (a : 1 ≤ f.1) (g : f.1 < w.1)
    (t : Fin 24) :
    solvedColoring n (oblNegEmb v f w a g t) = centCol (1, 0, 0) t ∧
    solvedColoring n (symOrbEmb v 0 nofun f w a (fun _ => g) t) = centCol (0, 0, 0) t :=
  have b0 := (symOrb_bounds 0 t).2.1
  ⟨(congrArg (faceColor n) (embSymPt_rhoZ n _ _)).trans
    (faceColor_embSymPt v _ ⟨b0.1, b0.2.1, (abs_neg _).trans_le b0.2.2⟩),
   faceColor_embSymPt v _ b0⟩
private lemma c5_uS {n : ℕ} (hn : 6 ≤ n) (q0 : Bool) :
    cayleyLogSobolev n (RubikGroup n) (c5_g n false q0) ≤
      2 / (((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) - 1) * (((n / 2 : ℕ) : ℝ) - 2) *
        Real.log ((Nat.factorial 24 / 2 : ℕ) : ℝ)) :=
  open Finset Equiv Fintype in by
  have v : 2 ≤ n := by omega
  let X (q : {x : centIdxFinset n // x.1.1 = 1}) :=
    symOrbHom v 0 nofun _ _ (c5_iq q).1 fun _ => (c5_iq q).2
  let H (q : {x : centIdxFinset n // x.1.1 = 1}) := oblNegHom v _ _ (c5_iq q).1 (c5_iq q).2
  have l a r Y : sliceTurn n a (depthSlice n r Y) ∈ RubikGroup n := by
    rw [c5_q]; exact qtmMove_mem_rubik n r _
  have x i : c5_B (c5_B i) = i := c5_ks.1 i
  let S := {g | ∃ h : g ∈ RubikGroup n, ∀ q, H q ⟨g, h⟩ = c5_B * X q ⟨g, h⟩ * c5_B}
  rcases c5_f24 with ⟨V, _, _, ⟨_, hV2, _⟩, hV, _, _, _⟩
  have F := c5_fc v S 1 V (by rw [one_mul, card_alt_fin (by omega : 2 ≤ 24), hV])
    (fun g q a b => H q g * b = c5_B * X q g * a * c5_B)
    (fun q => ⟨⟨(0, q.1.1.2), mem_filter.mpr
      ⟨mem_univ _, (c5_iq q).1, Or.inl ⟨rfl, (c5_iq q).2⟩⟩⟩, nofun⟩)
    (fun g k ⟨_, h⟩ q => by
      rw [(c5_cp v k q (c5_iq q).1 (c5_iq q).2).1, (c5_cp v k q (c5_iq q).1 (c5_iq q).2).2]
      have hq : H q (g * k.1) = c5_B * X q (g * k.1) * c5_B := h q
      simpa only [map_mul, mul_assoc] using hq)
    (fun _ _ _ => by
      classical rw [Nat.card_eq_fintype_card]
      exact card_le_one_iff_subsingleton.mpr ⟨fun a b =>
        Subtype.ext (Subtype.ext (mul_left_cancel (a.2.trans b.2.symm)))⟩) _ (c5_ci n)
  have h1 : (1 : Perm (Sticker n)) ∈ S := ⟨one_mem _, fun q => Equiv.ext fun t => by
    change H q 1 t = c5_B (X q 1 (c5_B t)); rw [map_one, map_one]; exact (x t).symm⟩
  have hi (g₀ : RubikGroup n) a₀ r Y (z : 1 ≤ r.1) :
      g₀.1 ∈ S → g₀.1 * sliceTurn n a₀ (depthSlice n r Y) ∈ S := fun ⟨_, h⟩ =>
    let u : RubikGroup n := ⟨_, l a₀ r Y⟩
    ⟨(g₀ * u).2, fun q => Equiv.ext fun t => by
      have hm := c5_km v a₀ r _ _ Y z (c5_iq q).1 (c5_iq q).2 (l a₀ r Y) (c5_B t)
      have hq : H q g₀ (H q u t) = c5_B (X q g₀ (c5_B (H q u t))) :=
        Perm.ext_iff.mp (show H q g₀ = c5_B * X q g₀ * c5_B from h q) (H q u t)
      change H q (g₀ * u) t = c5_B (X q (g₀ * u) (c5_B t))
      rw [map_mul, map_mul]; dsimp only [Perm.mul_apply]; rw [x] at hm; rw [hq, hm, x]⟩
  have hu : cayleyLogSobolev n (RubikGroup n) (c5_g n false q0) ≤
      2 / (((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) - 1) * (((n / 2 : ℕ) : ℝ) - 2) *
        Real.log (V : ℝ)) := (@c5_lu n hn q0 S V hV2 ⟨1, h1⟩ F hi).1
  rwa [hV] at hu
private lemma c5_uC {n : ℕ} (hn : 6 ≤ n) (q0 : Bool) :
    colorLogSobolev n (c5_g n false q0) ≤
      2 / (((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) - 1) * (((n / 2 : ℕ) : ℝ) - 2) *
        Real.log ((Nat.factorial 24 / (Nat.factorial 4) ^ 6 : ℕ) : ℝ)) :=
  open Finset Equiv Fintype in by
  have v : 2 ≤ n := by omega
  let o (q : {x : centIdxFinset n // x.1.1 = 1}) :=
    symOrbEmb v 0 nofun _ _ (c5_iq q).1 fun _ => (c5_iq q).2
  let X (q : {x : centIdxFinset n // x.1.1 = 1}) :=
    symOrbHom v 0 nofun _ _ (c5_iq q).1 fun _ => (c5_iq q).2
  let M (q : {x : centIdxFinset n // x.1.1 = 1}) := oblNegEmb v _ _ (c5_iq q).1 (c5_iq q).2
  let H (q : {x : centIdxFinset n // x.1.1 = 1}) := oblNegHom v _ _ (c5_iq q).1 (c5_iq q).2
  have l a r Y : sliceTurn n a (depthSlice n r Y) ∈ RubikGroup n := by
    rw [c5_q]; exact qtmMove_mem_rubik n r _
  let L := solvedColoring n
  let A := {c : Sticker n → Fin 6 | ∀ q i, c (M q (c5_B i)) = c (o q i)}
  let b := {g | colorStep n L g ∈ A}
  let s (q : {x : centIdxFinset n // x.1.1 = 1}) : {x : centIdxFinset n // x.1.1 ≠ 1} :=
    ⟨⟨(0, q.1.1.2), mem_filter.mpr ⟨mem_univ _, (c5_iq q).1, Or.inl ⟨rfl, (c5_iq q).2⟩⟩⟩, nofun⟩
  rcases c5_f24 with ⟨V, W0, Z, ⟨hWZ, _, hZ2⟩, hV, hW0, hZ, _⟩
  have Q := c5_fc v b W0 Z (by rw [hWZ, card_alt_fin (by omega : 2 ≤ 24), hV])
    (fun g q a b => ∀ j, centCol (1, 0, 0) (H q g (b j)) = centCol (0, 0, 0) ((X q g * a * c5_B) j))
    s (fun g0 k h q j => by
      rw [(c5_cp v k q (c5_iq q).1 (c5_iq q).2).1, (c5_cp v k q (c5_iq q).1 (c5_iq q).2).2]
      have hq : solvedColoring n (g0.1 (k.1.1 (M q (c5_B (c5_B j))))) =
          solvedColoring n (g0.1 (k.1.1 (o q (c5_B j)))) := h q (c5_B j)
      rwa [show c5_B (c5_B j) = j from c5_ks.1 j, oblNegHom_apply, oblNegHom_apply,
        symOrbHom_apply, symOrbHom_apply, (c5_d0 v _ _ (c5_iq q).1 (c5_iq q).2 _).1,
        (c5_d0 v _ _ (c5_iq q).1 (c5_iq q).2 _).2] at hq)
    (fun g0 q a0 => hW0.symm ▸ c5_cm.1 (H q g0) (X q g0 * a0.1 * c5_B)) _ (c5_ci n)
  rcases c5_cm.2 with ⟨g0, c⟩
  obtain ⟨k, h⟩ := (centProj_bij v).2 fun z => if z.1.1 = 1 then g0 else 1
  have hz : k.1.1 ∈ b := fun q t => by
    have h1 : H q k.1 = g0.1 := ((c5_cp v k q (c5_iq q).1 (c5_iq q).2).1).symm.trans
      (congrArg Subtype.val ((congrFun h q.1).trans (if_pos q.2)))
    have h0 : X q k.1 = 1 := ((c5_cp v k q (c5_iq q).1 (c5_iq q).2).2).symm.trans
      (congrArg Subtype.val ((congrFun h (s q).1).trans (if_neg nofun)))
    change solvedColoring n (k.1.1 (M q (c5_B t))) = solvedColoring n (k.1.1 (o q t))
    rw [oblNegHom_apply, symOrbHom_apply, h1, h0, (c5_d0 v _ _ (c5_iq q).1 (c5_iq q).2 _).1,
      (c5_d0 v _ _ (c5_iq q).1 (c5_iq q).2 _).2]
    exact (c (c5_B t)).trans (congrArg _ (c5_ks.1 t))
  have hi (g₀ : RubikGroup n) a₀ r Y (z : 1 ≤ r.1) :
      g₀.1 ∈ b → g₀.1 * sliceTurn n a₀ (depthSlice n r Y) ∈ b := fun h q t => by
    let u : RubikGroup n := ⟨_, l a₀ r Y⟩
    have hm := c5_km v a₀ r _ _ Y z (c5_iq q).1 (c5_iq q).2 (l a₀ r Y) t
    change L (g₀.1 (u.1 (M q (c5_B t)))) = L (g₀.1 (u.1 (o q t)))
    rw [oblNegHom_apply, hm, symOrbHom_apply]; exact h q (X q u t)
  have hw : colorLogSobolev n (c5_g n false q0) ≤
      2 / (((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) - 1) * (((n / 2 : ℕ) : ℝ) - 2) *
        Real.log (Z : ℝ)) := (@c5_lu n hn q0 b Z hZ2 ⟨k.1, hz⟩ Q hi).2 A rfl
  rwa [hZ] at hw

/-- Sharp cubic `Theta(1 / n ^ 3)` closure of the logarithmic Sobolev constant on both
`RubikGroup n` and `ColorConfigs n` in the fixed-center slice half-turn and quarter-turn metrics:
universal `Omega(1 / n ^ 3)` lower bound for all `n >= 2` and explicit antipodal-chiral
`O(1 / n ^ 3)` upper bounds for all `n >= 6` (writing `d = n / 2`). -/
theorem antipodal_chiral_log_sobolev_cubic_law :
    (∀ n : ℕ, 2 ≤ n →
      1 / (1000000 * (n : ℝ) ^ 3) ≤ cayleyLogSobolev n (RubikGroup n) (singmasterGens n) ∧
      cayleyLogSobolev n (RubikGroup n) (singmasterGens n) ≤
        colorLogSobolev n (singmasterGens n) ∧
      1 / (657000 * (n : ℝ) ^ 3) ≤ cayleyLogSobolev n (RubikGroup n) (sliceQuarterGens n) ∧
      cayleyLogSobolev n (RubikGroup n) (sliceQuarterGens n) ≤
        colorLogSobolev n (sliceQuarterGens n)) ∧
    (∀ n : ℕ, 6 ≤ n →
      let d := n / 2
      cayleyLogSobolev n (RubikGroup n) (singmasterGens n) ≤
        2 / ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          Real.log ((Nat.factorial 24 / 2 : ℕ) : ℝ)) ∧
      colorLogSobolev n (singmasterGens n) ≤
        2 / ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          Real.log ((Nat.factorial 24 / (Nat.factorial 4) ^ 6 : ℕ) : ℝ)) ∧
      cayleyLogSobolev n (RubikGroup n) (sliceQuarterGens n) ≤
        2 / ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          Real.log ((Nat.factorial 24 / 2 : ℕ) : ℝ)) ∧
      colorLogSobolev n (sliceQuarterGens n) ≤
        2 / ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          Real.log ((Nat.factorial 24 / (Nat.factorial 4) ^ 6 : ℕ) : ℝ))) :=
  ⟨fun n h => ⟨@c5_lb n h false, (c5_l h false false).2.2.1, @c5_lb n h true,
    (c5_l h false true).2.2.1⟩,
   fun n hn => ⟨@c5_uS n hn false, @c5_uC n hn false, @c5_uS n hn true, @c5_uC n hn true⟩⟩

/-- Two-sided total-variation mixing-time bounds `n ^ 2 / log n <= t_mix(1 / 4) <= O(n ^ 3)` on
`ColorConfigs n` and `RubikGroup n` in the slice and wide half-turn metrics for every `n >= 2`,
together with exact counting lower bounds `388` for `n = 15` and `489` for `n = 17`. -/
theorem mixing_time_bounds_and_large_cubes :
    (∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ 2 / Real.log (n : ℝ) ≤
        (colorMixingTime n (singmasterGens n) (1 / 4) : ℝ) ∧
      colorMixingTime n (singmasterGens n) (1 / 4) ≤
        cayleyMixingTime n (RubikGroup n) (singmasterGens n) (1 / 4) ∧
      cayleyMixingTime n (RubikGroup n) (singmasterGens n) (1 / 4) ≤ 18000 * n ^ 3 ∧
      (n : ℝ) ^ 2 / Real.log (n : ℝ) ≤
        (colorMixingTime n (wideGens n) (1 / 4) : ℝ) ∧
      colorMixingTime n (wideGens n) (1 / 4) ≤
        cayleyMixingTime n (RubikGroup n) (wideGens n) (1 / 4) ∧
      cayleyMixingTime n (RubikGroup n) (wideGens n) (1 / 4) ≤ 72000 * n ^ 3) ∧
    388 ≤ colorMixingTime 15 (singmasterGens 15) (1 / 4) ∧
    489 ≤ colorMixingTime 17 (singmasterGens 17) (1 / 4) := open Real Bool in by
  let G := rubik_group_and_color_orders; let R := RubikGroup; let C := ColorConfigs
  let A n w := c5_g n w false; let B n S := colorMixingTime n S (1 / 4); let c := @Nat.card
  let F := Nat.factorial; let E := F 8 * 3 ^ 7; let D := E * F 12 * 2 ^ 10; let M := F 24 / F 4 ^ 6
  rcases (by norm_num [F, E, D, M, Nat.factorial] : F 24 ≤ 2 ^ 80 ∧ 4 * D ≤ 2 ^ 68 ∧ 2 ^ 79 ≤ F 24 ∧
    2 ^ 51 ≤ M ∧ 2 ^ 27 ≤ 3 * E ∧ 2 ^ 66 ≤ 3 * D ∧ 2 ^ 103 ≤ M ^ 2) with ⟨o, p, r, s, u, v, y⟩
  have J {a b} := @Nat.pow_le_pow_left a b; have K {a b} := @Nat.pow_le_pow_right 2 (by omega) a b
  have L {a b c x y z u v} (d : a ≤ x) (e : b ≤ y) (f : c ≤ z) : a * b ^ u * c ^ v ≤ x * y ^ u * z ^
      v := Nat.mul_le_mul (Nat.mul_le_mul d (J e u)) (J f v)
  let H k := 66 + 79 * (k - 1) + 103 * (k * (k - 1) / 2)
  have N {k} (_ : 1 ≤ k) : 2 ^ H k ≤ 3 * Nat.card (C (2 * k + 1)) := by
    rw [((G (2 * k + 1) (by omega)).2 ⟨k, rfl⟩).2.2, show (2 * k + 1) / 2 = k by omega,
      ← Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd, pow_mul, ← mul_assoc, ← mul_assoc]
    simp only [H, pow_add, pow_mul]; exact L v r y
  have O {n} (h : 2 ≤ n) : 4 * Nat.card (R n) ≤ 2 ^ (20 * n ^ 2) ∧ 2 ^ (7 * n ^ 2 - 1) ≤ 3 *
      Nat.card (C n) := by
    have d := G n h; have Z {a q} (b : a ≤ 2 ^ 68) (e : q ≤ n / 2 * (n / 2 - 1)) : a * F 24 ^ (n / 2
      - 1) * (F 24 / 2) ^ q ≤ 2 ^ (20 * n ^ 2) := (L b o ((Nat.div_le_self _ _).trans o)).trans
      (by
        simp only [← pow_mul, ← pow_add]; refine K ?_
        have f : 4 * (n / 2) ^ 2 ≤ n ^ 2 := (show _ = (2 * (n / 2)) ^ 2 by ring1).trans_le (J
          (by omega) 2)
        zify [show 1 ≤ n / 2 by omega] at e f ⊢; nlinarith)
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨by
        rw [(d.1 ⟨k, rfl⟩).1, ← mul_assoc, ← mul_assoc]; exact Z (le_trans (by norm_num) p)
          (by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)), by
        rw [(d.1 ⟨k, rfl⟩).2.2, show (k + k) / 2 = k by omega, ← mul_assoc, ← mul_assoc]
        exact (K (by zify [show 1 ≤ k by omega, show 1 ≤ 7 * (k + k) ^ 2 by nlinarith]; nlinarith :
          _ ≤ 27 + 79 * (k - 1) + 51 * (k - 1) ^ 2)).trans (by
            simp only [pow_add, pow_mul]; exact L u r s)⟩
    · exact ⟨by rw [(d.2 ⟨k, rfl⟩).1, ← mul_assoc, ← mul_assoc]; exact Z p le_rfl, (K (by
          rcases k with _ | m; · omega
          have : 2 * ((m + 1) * m / 2) = m ^ 2 + m := (Nat.mul_div_cancel' (Nat.even_mul_pred_self
            (m + 1)).two_dvd).trans (show (m + 1) * m = _ by ring1)
          have : 7 * (2 * (m + 1) + 1) ^ 2 = 28 * m ^ 2 + 84 * m + 63 := by ring1
          exact Nat.sub_le_of_le_add
            (by change _ ≤ 66 + 79 * m + 103 * ((m + 1) * m / 2) + 1; omega))).trans
        (N (by omega))⟩
  have X : log 2 < 13 / 18 ∧ 17 / 25 < log 2 :=
    ⟨by have h := log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < (19 / 18) ^ 13)
        rw [log_pow] at h; norm_num at h; linarith [log_le_sub_one_of_pos (by norm_num :
          (0 : ℝ) < 19 / 18)],
     by have h := log_lt_log (by norm_num) (by norm_num : (50 / 49 : ℝ) ^ 34 < 2)
        rw [log_pow] at h; norm_num at h
        linarith [log_inv (50 / 49 : ℝ),
          log_le_sub_one_of_pos (show (0 : ℝ) < (50 / 49)⁻¹ by norm_num)]⟩
  have P {n} (h : 2 ≤ n) w : cayleyTVDist n (R n) (A n w) ((if w then 72000 else 18000) * n ^ 3) ≤ 1
      / 4 := by
    have q := c5_c h w false; have g := (card_rubik_color_ge_two h).1
    let T := (if w then 72000 else 18000) * n ^ 3; have : (2 : ℝ) ≤ n := by exact_mod_cast h
    let a : ℝ := 1 / ((if w then 9936 else 2484) * n); have : 0 < a ∧ a ≤ 1 / 2 := by
      cases w <;> simp only [a, ite_true, false_eq_true, ite_false] <;> exact
        ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)⟩
    have v := cayley_tv_le_of_gap n (R n) _ g q.2.1 q.2.2.1 q.2.2.2 this.1
      (by have u := universal_spectral_gap_all_models n h; cases w; exacts [u.1.1, u.2.2.1.1])
      (by have l := lower_spectrum_dichotomy n h
          have : cayleyMinEigenvalue n (R n) (A n w) = -1 / 3 := by cases w; exacts [l.1, l.2.2.1]
          linarith) (by linarith) T
    have e : 2 * a * T = 1000 / 69 * n ^ 2 := by
      cases w <;> simp only [a, T, ite_true, false_eq_true, ite_false] <;> push_cast <;>
        field_simp <;> ring1
    have f : (0 : ℝ) < 4 * Nat.card (R n) := mul_pos (by norm_num) (Nat.cast_pos.mpr (lt_of_lt_of_le
      (by omega) g))
    have := mul_le_mul_of_nonneg_right ((exp_log f).symm.trans_le (exp_le_exp.mpr ((log_le_log f
      (by exact_mod_cast (O h).1 : _ ≤ (2 : ℝ) ^ (20 * n ^ 2))).trans
      (by rw [log_pow, e]; push_cast; nlinarith only [X.1, sq_nonneg (n : ℝ)] : _ ≤ 2 * a * T))))
      (exp_nonneg (-(2 * a * T)))
    rw [← exp_add, add_neg_cancel, exp_zero] at this
    rw [show -2 * a * (T : ℝ) = -(2 * a * T) by ring1] at v
    exact le_of_sq_le_sq (by linarith only [v, this] : _ ^ 2 ≤ (1 / 4 : ℝ) ^ 2) (by norm_num)
  have Q {n} (d : 2 ≤ n) w m (e : colorTVDist n (A n w) m ≤ 1 / 4) : 3 * c (C n) ≤ 4 * c (A n w) ^ m
      := by
    have p := c5_c d w false; have : (0 : ℝ) < c (C n) := Nat.cast_pos.mpr (lt_of_lt_of_le
      (by omega) (card_rubik_color_ge_two d).2.2)
    have := (le_div_iff₀ this).mp (by
      linarith [color_tv_counting_lower n _ p.2.1 (by
        rintro _ ⟨g, h, rfl⟩ s u; exact ⟨g * s⁻¹, mul_mem h (inv_mem (p.2.2.1 u)), rfl⟩) ⟨1, one_mem
        _, rfl⟩ m] : (3 / 4 : ℝ) ≤ c (A n w) ^ m / c (C n))
    exact_mod_cast (by linarith : 3 * (c (C n) : ℝ) ≤ 4 * (c _ : ℝ) ^ m)
  have V {n} h w : {m | colorTVDist n (A n w) m ≤ 1 / 4}.Nonempty := ⟨_, ((c5_l h w false).2.2.2
    _).trans (P h w)⟩
  have U {n : ℕ} (h : 2 ≤ n) w : (n : ℝ) ^ 2 / log n ≤ B n (A n w) := by
    let t := B n (A n w); have a := (O h).2.trans (Q h w t (Nat.sInf_mem (V h w)))
    have q : 4 ≤ n ^ 2 := by nlinarith only [h]
    have f : (4 : ℝ) ≤ n ^ 2 := by exact_mod_cast q
    rw [show 7 * n ^ 2 - 1 = (7 * n ^ 2 - 3) + 2 by omega, pow_add, show 2 ^ 2 = 4 from rfl] at a
    have b : (2 ^ (7 * n ^ 2 - 3)) ^ 5 ≤ (n ^ 21) ^ t :=
      (J (by omega : 2 ^ (7 * n ^ 2 - 3) ≤ c (A n w) ^ t) 5).trans (by
      rw [← pow_mul, mul_comm t, pow_mul]; exact J ((J (by
        dsimp only [c]; rw [(c5_c h w false).1, if_neg nofun]; omega : _ ≤ 9 * n) 5).trans (by
          rw [mul_pow, show n ^ 21 = n ^ 16 * n ^ 5 by ring1]
          exact Nat.mul_le_mul_right _ (le_trans (by norm_num) (J h 16)))) t)
    have d := log_le_log (by positivity)
      (by exact_mod_cast b : ((2 : ℝ) ^ _) ^ 5 ≤ ((n : ℝ) ^ _) ^ t)
    simp only [log_pow, Nat.cast_sub (by omega : 3 ≤ 7 * n ^ 2)] at d; push_cast at d
    rw [div_le_iff₀ (log_pos (by exact_mod_cast (by omega : 1 < n)))]; change _ ≤ (t : ℝ) * _
    linarith only [d, f, mul_le_mul_of_nonneg_left X.2.le
      (by linarith only [f] : (0 : ℝ) ≤ 7 * (n : ℝ) ^ 2 - 3)]
  have W k a r b u v (d : 1 ≤ k) (e : 4 * (18 * k) ^ a < 2 ^ u) (f : (18 * k) ^ r ≤ 2 ^ v) (g : u +
    v * b = H k) : a + r * b + 1 ≤ B (2 * k + 1) (singmasterGens (2 * k + 1)) := le_csInf (V
    (by omega) false) fun m i => not_lt.mp fun _ => by
      have q := (N d).trans (Q (n := 2 * k + 1) (by omega) false m i); dsimp only [c] at q
      rw [(c5_c (n := 2 * k + 1) (by omega) false false).1, if_neg nofun, show (2 * k + 1) / 2 = k
        by omega, ← g, pow_add, pow_mul] at q
      exact absurd (q.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega)
        (by omega : m ≤ a + r * b)))) (not_le.mpr (by
        rw [pow_add, pow_mul, ← mul_assoc]
        exact Nat.mul_lt_mul_of_lt_of_le e (J f b) (by positivity)))
  refine ⟨fun n h => ?_, W 7 27 45 8 191 314 (by omega) (by norm_num) (by
      rw [show 45 = 15 * 3 from rfl, pow_mul]
      exact ((J (by norm_num : _ ≤ 203 * 2 ^ 97) 3).trans
        (by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by norm_num) :
          _ ≤ 2 ^ 23 * (2 ^ 97) ^ 3)).trans_eq (by rw [← pow_mul, ← pow_add])) rfl,
    W 8 5 23 21 38 165 (by omega) (by norm_num)
    (by norm_num) rfl⟩
  have m w : _ ∧ _ ∧ cayleyMixingTime n _ _ _ ≤ _ := let p := (c5_c h w false).2; ⟨U h w,
    colorMixingTime_le_cayleyMixingTime n _ (card_rubik_color_ge_two h).2.2 p.1 p.2.1 _ ⟨_, P h w⟩,
    Nat.sInf_le (P h w)⟩
  exact ⟨(m false).1, (m false).2.1, (m false).2.2, m true⟩

end Mathoverflow438553

end
