import WikiPhysics.Basic

/-!
# Hawking area theorem (משפט השטח של הוקינג)

Experimental axioms (GW250114, LIGO–Virgo–KAGRA 2025): component masses
`m₁ ∈ [32.8, 34.8]`, `m₂ ∈ [30.9, 33.0]` M☉ (the published 90% intervals), and
remnant `M_f ∈ [61.7, 63.7]` M☉, `χ_f ∈ [0.66, 0.70]` (**our** bars around the
reported values). Units `G = c = 1`, areas in units of `16π M☉²`.

* Initial area bound: nonspinning holes have the largest area at given mass,
  so `A_i ≤ m₁² + m₂²`.
* Remnant: `A_f = M_f² (1 + √(1 − χ_f²)) / 2`.
* `area_law_within_error_bar`: every allowed value gives `A_f > A_i`
  (in fact `A_f ≥ 3262 > 2300.04 ≥ A_i`).

Theory checks:
* `kerr_area_identity`: `r₊² + a² = 2 M r₊` when `r₊² − 2 M r₊ + a² = 0`;
* `focusing_bound`: if `1/θ ≥ 1/θ₀ + λ/2` with `θ₀ < 0` and `θ < 0`, then
  `λ < −2/θ₀` (the caustic is reached before `λ = 2/|θ₀|`);
* `no_bifurcation`: `M₁, M₂ > 0`, `M₁ + M₂ ≤ M` ⟹ `M₁² + M₂² < M²`;
* `equal_mass_bound`: `M_f² ≥ 2m²` ⟹ radiated fraction `≤ 1 − √2/2 < 0.293`.
-/

namespace WikiPhysics.HawkingArea

axiom m1 : ℝ
axiom m2 : ℝ
axiom Mf : ℝ
axiom chif : ℝ
axiom m1_bounds : 32.8 ≤ m1 ∧ m1 ≤ 34.8
axiom m2_bounds : 30.9 ≤ m2 ∧ m2 ≤ 33.0
axiom Mf_bounds : 61.7 ≤ Mf ∧ Mf ≤ 63.7
axiom chif_bounds : 0.66 ≤ chif ∧ chif ≤ 0.70

/-- Upper bound on the initial area (nonspinning), units 16π M☉². -/
noncomputable def Ai : ℝ := m1 ^ 2 + m2 ^ 2

/-- Kerr remnant area, units 16π M☉². -/
noncomputable def Af : ℝ := Mf ^ 2 * (1 + Real.sqrt (1 - chif ^ 2)) / 2

theorem Ai_le : Ai ≤ 2300.04 := by
  obtain ⟨a1, a2⟩ := m1_bounds; obtain ⟨b1, b2⟩ := m2_bounds
  unfold Ai; nlinarith

theorem sqrt_ge : 0.714 ≤ Real.sqrt (1 - chif ^ 2) := by
  obtain ⟨c1, c2⟩ := chif_bounds
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem Af_ge : 3262 ≤ Af := by
  obtain ⟨f1, f2⟩ := Mf_bounds
  have hs := sqrt_ge
  have hM : (61.7 : ℝ) ^ 2 ≤ Mf ^ 2 := by nlinarith
  unfold Af
  have : (61.7 : ℝ) ^ 2 * (1 + 0.714) ≤ Mf ^ 2 * (1 + Real.sqrt (1 - chif ^ 2)) := by
    apply mul_le_mul hM (by linarith) (by norm_num) (by positivity)
  nlinarith

theorem area_law_within_error_bar : Ai < Af := by
  have := Ai_le; have := Af_ge; linarith

theorem kerr_area_identity (M a r : ℝ) (h : r ^ 2 - 2 * M * r + a ^ 2 = 0) :
    r ^ 2 + a ^ 2 = 2 * M * r := by linarith

theorem focusing_bound (θ₀ θ lam : ℝ) (h0 : θ₀ < 0) (hθ : θ < 0)
    (h : 1 / θ₀ + lam / 2 ≤ 1 / θ) : lam < -2 / θ₀ := by
  have h1 : 1 / θ < 0 := by rw [one_div]; exact inv_lt_zero.mpr hθ
  have h2 : lam / 2 < -(1 / θ₀) := by linarith
  have h3 : -2 / θ₀ = 2 * (-(1 / θ₀)) := by ring
  rw [h3]; linarith

theorem no_bifurcation (M M₁ M₂ : ℝ) (h1 : 0 < M₁) (h2 : 0 < M₂) (h : M₁ + M₂ ≤ M) :
    M₁ ^ 2 + M₂ ^ 2 < M ^ 2 := by
  have : (M₁ + M₂) ^ 2 ≤ M ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) h
  nlinarith

theorem equal_mass_bound (m Mf' : ℝ) (hm : 0 < m) (hf : 0 ≤ Mf') (h : 2 * m ^ 2 ≤ Mf' ^ 2) :
    (2 * m - Mf') / (2 * m) < 0.293 := by
  have hs : (1.414 : ℝ) * m ≤ Mf' := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

end WikiPhysics.HawkingArea
