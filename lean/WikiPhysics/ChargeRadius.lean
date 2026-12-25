import WikiPhysics.Basic

/-!
# Charge radius (רדיוס מטען)

**Experimental axiom**: the rms charge radius of ²⁰⁸Pb, `5.5012 fm` (Angeli & Marinova, 2013),
with *our* bar of ±1 % (the published uncertainty, 0.0013 fm, is far smaller; the uniform-sphere
model with the empirical `r₀ = 1.2 fm` is only claimed to that level, and `r₀` is itself fitted to
radii of many nuclei, so this is a consistency check).
* `pb208_within_error_bar`: `√(3/5) · 1.2 · 208^{1/3}` fm lies in the bar
  (proved via its square, `0.6 · 1.44 · 208^{2/3}`, using `5.925² < 208^{2/3}`-type bounds on
  `t = 208^{1/3}` given as `t³ = 208`);
* `old_r0_outside`: with `r₀ = 1.4 fm` the rms radius 6.43 fm falls outside.

Exact checks:
* uniform sphere: `⟨r²⟩ = (∫₀ᴿ r⁴ dr)/(∫₀ᴿ r² dr) = 3R²/5`;
* form-factor slope: `1 − Q²⟨r²⟩/6` with `⟨r²⟩ = 3R²/5` equals `1 − Q²R²/10`, the small-`x`
  expansion of `3(sin x − x cos x)/x³ ≈ 1 − x²/10` with `x = QR`;
* leading finite-size shift of the 2S level of muonic hydrogen,
  `(1/12) α⁴ (m_r c²)³ r²/(ħc)²`, is between 5.19 and 5.21 meV per fm² (`m_r c² = 94.964 MeV`).
-/

namespace WikiPhysics.ChargeRadius

open WikiPhysics

theorem uniform_sphere (R : ℝ) (hR : 0 < R) :
    (∫ r in (0:ℝ)..R, r ^ 4) / (∫ r in (0:ℝ)..R, r ^ 2) = 3 * R ^ 2 / 5 := by
  rw [integral_pow, integral_pow]
  have : R ^ 3 ≠ 0 := by positivity
  field_simp
  ring

theorem slope_consistency (Q R : ℝ) : 1 - Q ^ 2 * (3 * R ^ 2 / 5) / 6 = 1 - (Q * R) ^ 2 / 10 := by ring

/-- Muonic-hydrogen finite-size coefficient in meV/fm². -/
noncomputable def coeff : ℝ := 1 / 12 * (1 / 137.035999) ^ 4 * 94.964 ^ 3 / 197.3269804 ^ 2 * 1e9

theorem coeff_value : (5.19:ℝ) < coeff ∧ coeff < 5.21 := by unfold coeff; constructor <;> norm_num

axiom r_Pb : ℝ
noncomputable def pb_bar : Bar := ⟨5.5012 * 0.99, 5.5012 * 1.01⟩
axiom r_Pb_bar : pb_bar.mem r_Pb

/-- rms radius of a uniform sphere `R = r₀ t` with `t³ = A`. -/
noncomputable def rms (r0 t : ℝ) : ℝ := Real.sqrt (3 / 5) * r0 * t

theorem t_bounds (t : ℝ) (ht : 0 < t) (h : t ^ 3 = 208) : 5.924 < t ∧ t < 5.925 := by
  constructor
  · by_contra hc; push_neg at hc
    have : t ^ 3 ≤ 5.924 ^ 3 := by apply pow_le_pow_left₀ ht.le hc
    norm_num at this; linarith
  · by_contra hc; push_neg at hc
    have : (5.925:ℝ) ^ 3 ≤ t ^ 3 := by apply pow_le_pow_left₀ (by norm_num) hc
    norm_num at this; linarith

theorem pb208_within_error_bar (t : ℝ) (ht : 0 < t) (h : t ^ 3 = 208) : pb_bar.mem (rms 1.2 t) := by
  have hb := t_bounds t ht h
  have s1 : (0.7745:ℝ) < Real.sqrt (3 / 5) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (3 / 5) < (0.7746:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  simp only [pb_bar, Bar.mem, rms]
  constructor <;> nlinarith [mul_lt_mul'' s1 hb.1 (by norm_num) (by norm_num),
    mul_lt_mul'' s2 hb.2 (Real.sqrt_nonneg _) ht.le]

theorem old_r0_outside (t : ℝ) (ht : 0 < t) (h : t ^ 3 = 208) : ¬ pb_bar.mem (rms 1.4 t) := by
  have hb := t_bounds t ht h
  have s1 : (0.7745:ℝ) < Real.sqrt (3 / 5) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  simp only [pb_bar, Bar.mem, rms]
  intro hm
  nlinarith [hm.2, mul_lt_mul'' s1 hb.1 (by norm_num) (by norm_num)]

end WikiPhysics.ChargeRadius
