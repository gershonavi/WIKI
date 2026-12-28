import WikiPhysics.Basic

/-!
# Piezoelectricity — פיאזואלקטריות

* `no_dipole_at_rest`, `arm_model`: the three-arm model: sum of heights is zero at 30°, and p = −3 q L ε to first order.
* `inversion_forbids`: if P = dσ and also −P = dσ, then P = 0.
* `cube_voltage`, `stack`, `coupling`: numbers of the article; `watch`: 2^15.

**Experimental axioms (bars are OURS)**: published values for α-quartz differ from laboratory to laboratory, and the source (The Constants of Alpha Quartz, IEEE UFFC) gives no
error bands. The bar is the RANGE of the values listed there: d₁₁ between 2.25 and 2.30, d₁₄ between 0.57 and 0.85 (1e−12 C/N), e₁₁ between 0.171 and 0.180 C/m².
The stiffnesses c₆₆ = 39.88 and |c₁₄| = 17.91 GPa from the same source are plain numbers.
`e11_from_d`: the value of e₁₁ derived from d₁₁, d₁₄ lies between 0.164 and 0.174; `e11_within_error_bar`: for the values quoted in the
article it is 0.1714, inside the bar of e₁₁.

**Not checked:** the 32 classes, ceramics, resonator theory.
-/

namespace WikiPhysics.Piezoelectricity

noncomputable section

theorem no_dipole_at_rest (L : ℝ) : L - 2 * (L * Real.sin (Real.pi / 6)) = 0 := by
  rw [Real.sin_pi_div_six]; ring

/-- a = √3 stands for the geometry of 30°: p = −a q L δ and ε = δ/a -/
theorem arm_model (q L δ ε a : ℝ) (ha : a ^ 2 = 3) (ha0 : a ≠ 0) (h : ε = δ / a) : -(a * q * L * δ) = -(3 * q * L * ε) := by
  have : δ = a * ε := by rw [h]; first | (field_simp; done) | (field_simp; ring1)
  rw [this]
  linear_combination -(q * L * ε) * ha

theorem inversion_forbids (P d σ : ℝ) (h1 : P = d * σ) (h2 : -P = d * σ) : P = 0 := by linarith

theorem cube_voltage : (11500 : ℝ) < 2.3e-12 * 2000 / (4.5 * 8.854e-12 * (1e-4 / 1e-2)) ∧
    (2.3e-12 * 2000 / (4.5 * 8.854e-12 * (1e-4 / 1e-2)) : ℝ) < 11600 := by constructor <;> norm_num

theorem stack : (100 * (400e-12) * 100 : ℝ) = 4e-6 := by norm_num

theorem coupling : (0.0103 : ℝ) < (2.3e-12) ^ 2 / (4.5 * 8.854e-12 * 12.77e-12) ∧ ((2.3e-12) ^ 2 / (4.5 * 8.854e-12 * 12.77e-12) : ℝ) < 0.0105 := by
  constructor <;> norm_num

theorem watch : (2 : ℕ) ^ 15 = 32768 := by norm_num

axiom d11 : ℝ
axiom d14 : ℝ
axiom e11 : ℝ
/-- 1e−12 C/N; range of published values (our bar) -/
axiom d11_bar : (2.25 : ℝ) ≤ d11 ∧ d11 ≤ 2.30
axiom d14_bar : (0.57 : ℝ) ≤ d14 ∧ d14 ≤ 0.85
/-- C/m²; range of published values (our bar) -/
axiom e11_bar : (0.171 : ℝ) ≤ e11 ∧ e11 ≤ 0.180

/-- units: GPa · 1e−12 C/N = 1e−3 C/m² -/
def ePred (a b : ℝ) : ℝ := (2 * 39.88 * a - 17.91 * b) * 1e-3

theorem e11_from_d : (0.164 : ℝ) < ePred d11 d14 ∧ ePred d11 d14 < (0.174 : ℝ) := by
  obtain ⟨a, b⟩ := d11_bar
  obtain ⟨p, q⟩ := d14_bar
  unfold ePred
  constructor <;> linarith

theorem e11_within_error_bar : (0.171 : ℝ) ≤ ePred 2.30 0.67 ∧ ePred 2.30 0.67 ≤ (0.180 : ℝ) := by
  unfold ePred; constructor <;> norm_num

end

end WikiPhysics.Piezoelectricity
