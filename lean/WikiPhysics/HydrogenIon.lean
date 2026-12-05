import WikiPhysics.Basic

/-!
# Hydrogen ion

Checks for the Hebrew article "יון מימן":

* with the measured proton charge radius 0.84075 ± 0.00064 fm (an axiom) and the Na⁺ ionic radius 102 pm,
  the ratio of surface charge densities `(r_Na/r_p)²` is 1.4–1.5 × 10¹⁰ (the "2×10¹⁰" quoted in the English
  article), while the ratio of volume charge densities `(r_Na/r_p)³` is 1.7–1.8 × 10¹⁵;
* the total binding of H⁻ is 13.6057 + 0.7542 = 14.36 eV;
* neutral water: `(10⁻⁷)² = 10⁻¹⁴`;
* a pH drop of 0.1 multiplies [H⁺] by `10^{0.1}`, which is between 1.258 and 1.260 (+26 %);
* in the carbonate system the three fractions sum to 1, and the carbonate fraction falls from pH 8.2 to 8.1
  (seawater pK₁ = 5.86, pK₂ = 8.92) — adding CO₂ lowers, not raises, the carbonate ion.
-/

namespace WikiPhysics.HydrogenIon

open WikiPhysics

/-- Proton charge radius (fm), CODATA 2022. -/
axiom rp_meas : ℝ
axiom rp_meas_bar : (pm 0.84075 0.00064).mem rp_meas

theorem surface_ratio (rp : ℝ) (h : (pm 0.84075 0.00064).mem rp) :
    1.4e10 < (102e3 / rp) ^ 2 ∧ (102e3 / rp) ^ 2 < 1.5e10 := by
  obtain ⟨h1, h2⟩ := h
  simp only [pm] at h1 h2
  have hp : 0 < rp := by linarith
  rw [div_pow]
  have hp2 : 0 < rp ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp2]; nlinarith
  · rw [div_lt_iff₀ hp2]; nlinarith

theorem volume_ratio (rp : ℝ) (h : (pm 0.84075 0.00064).mem rp) :
    1.7e15 < (102e3 / rp) ^ 3 ∧ (102e3 / rp) ^ 3 < 1.8e15 := by
  obtain ⟨h1, h2⟩ := h
  simp only [pm] at h1 h2
  have hp : 0 < rp := by linarith
  rw [div_pow]
  have hp3 : 0 < rp ^ 3 := by positivity
  have c1 : (0.84011 : ℝ) ^ 3 ≤ rp ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have c2 : rp ^ 3 ≤ (0.84139 : ℝ) ^ 3 := pow_le_pow_left₀ hp.le (by linarith) 3
  constructor
  · rw [lt_div_iff₀ hp3]; nlinarith
  · rw [div_lt_iff₀ hp3]; nlinarith

theorem hydride_binding : (13.6057 : ℝ) + 0.7542 = 14.3599 := by norm_num

theorem neutral_water : ((1e-7 : ℝ)) ^ 2 = 1e-14 := by norm_num

/-- `x = 10^{0.1}` is pinned down by `x¹⁰ = 10`. -/
theorem pH_step (x : ℝ) (hx : 0 < x) (h : x ^ 10 = 10) : 1.258 < x ∧ x < 1.260 := by
  constructor
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ hx.le hc 10
    norm_num at this; linarith
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 10
    norm_num at this; linarith

theorem fractions_sum (H K1 K2 : ℝ) (hD : H ^ 2 + K1 * H + K1 * K2 ≠ 0) :
    H ^ 2 / (H ^ 2 + K1 * H + K1 * K2) + K1 * H / (H ^ 2 + K1 * H + K1 * K2) +
      K1 * K2 / (H ^ 2 + K1 * H + K1 * K2) = 1 := by
  rw [← add_div, ← add_div, div_self hD]

/-- `K₁ = 10^{−5.86} ≈ 1.380×10⁻⁶`, `K₂ = 10^{−8.92} ≈ 1.202×10⁻⁹`, `[H⁺] = 6.310×10⁻⁹` (8.2), `7.943×10⁻⁹` (8.1). -/
theorem carbonate_falls :
    1.380e-6 * 1.202e-9 / ((7.943e-9) ^ 2 + 1.380e-6 * 7.943e-9 + 1.380e-6 * 1.202e-9) <
      (1.380e-6 * 1.202e-9 / ((6.310e-9) ^ 2 + 1.380e-6 * 6.310e-9 + 1.380e-6 * 1.202e-9) : ℝ) := by
  norm_num

end WikiPhysics.HydrogenIon
