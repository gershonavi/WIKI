import Mathlib

/-!
# Thomas precession — פרסציית תומאס

* `boost_product`: the product of the two 0.6c boosts, with rational entries; `boost_product_not_symm`.
* `rotation_angle`: tan θ = (9/16)/(5/2) = 0.225, which equals 2t/(1 − t²) for t = 1/9.
* `half_angle_formula`: for perpendicular boosts, 2t/(1 − t²) = p₁p₂/(γ₁ + γ₂) with t = p₁p₂/((1+γ₁)(1+γ₂)),
  p = γβ, p² = γ² − 1.
* `circular_rate`: γ²β²/(γ + 1) = γ − 1.
* `thomas_half`, `muon_difference`: the factor ½ and ω_s − ω_c = a·eB/m.
* `muon_frequency`: 228–230 kHz at 1.45 T.
* `with_thomas_within_error_bar`, `without_thomas_excluded`: the 2p fine-structure interval of hydrogen.

One experimental axiom: the 2P₃/₂–2P₁/₂ interval, 10.969 GHz, with OUR bar of ±0.030 GHz. The measured
interval is known far better; the bar is wide because the formula α²E_R/(16h) leaves out the electron's
anomalous moment and the reduced mass. The Lorentz-group derivation of ω_T is not formalised beyond the
perpendicular-boost algebra.
-/

namespace WikiPhysics.ThomasPrecession

noncomputable section

open Real

def Bx : Matrix (Fin 3) (Fin 3) ℚ := !![5/4, 3/4, 0; 3/4, 5/4, 0; 0, 0, 1]
def By : Matrix (Fin 3) (Fin 3) ℚ := !![5/4, 0, 3/4; 0, 1, 0; 3/4, 0, 5/4]
def M : Matrix (Fin 3) (Fin 3) ℚ := !![25/16, 15/16, 3/4; 3/4, 5/4, 0; 15/16, 9/16, 5/4]

theorem boost_product : By * Bx = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [By, Bx, M, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem boost_product_not_symm : M 0 1 ≠ M 1 0 := by
  first | (simp [M]; done) | (simp [M]; norm_num) | norm_num [M]

theorem rotation_angle :
    ((9 / 16 : ℚ) / (5 / 2) = 0.225) ∧ (2 * (1 / 9 : ℚ) / (1 - (1 / 9) ^ 2) = 0.225) := by
  constructor <;> norm_num

theorem half_angle_formula (g1 g2 p1 p2 : ℝ) (h1 : 1 ≤ g1) (h2 : 1 ≤ g2)
    (e1 : p1 ^ 2 = g1 ^ 2 - 1) (e2 : p2 ^ 2 = g2 ^ 2 - 1) :
    2 * (p1 * p2 / ((1 + g1) * (1 + g2)))
      = p1 * p2 / (g1 + g2) * (1 - (p1 * p2 / ((1 + g1) * (1 + g2))) ^ 2) := by
  have a1 : (0 : ℝ) < 1 + g1 := by linarith
  have a2 : (0 : ℝ) < 1 + g2 := by linarith
  have a3 : (0 : ℝ) < g1 + g2 := by linarith
  have n1 := a1.ne'
  have n2 := a2.ne'
  have n3 := a3.ne'
  have hD : (1 + g1) * (1 + g2) ≠ 0 := mul_ne_zero n1 n2
  have s : (p1 * p2 / ((1 + g1) * (1 + g2))) ^ 2 = (g1 - 1) * (g2 - 1) / ((1 + g1) * (1 + g2)) := by
    rw [div_pow, mul_pow, e1, e2]
    rw [div_eq_div_iff (pow_ne_zero 2 hD) hD]
    ring
  have t : 1 - (g1 - 1) * (g2 - 1) / ((1 + g1) * (1 + g2)) = 2 * (g1 + g2) / ((1 + g1) * (1 + g2)) := by
    rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    ring
  rw [s, t]
  first | (field_simp; ring) | field_simp

theorem circular_rate (g b : ℝ) (hg : 1 ≤ g) (h : g ^ 2 * b ^ 2 = g ^ 2 - 1) :
    g ^ 2 * b ^ 2 / (g + 1) = g - 1 := by
  rw [h, div_eq_iff (by linarith)]; ring

theorem thomas_half (v a c : ℝ) : v * a / c ^ 2 - v * a / (2 * c ^ 2) = (v * a / c ^ 2) / 2 := by
  rw [show v * a / (2 * c ^ 2) = (v * a / c ^ 2) / 2 by rw [div_div, mul_comm (c ^ 2) 2]]
  ring

/-- ω in units of eB/m: g/2 − (γ−1)/γ minus the cyclotron 1/γ is a = (g − 2)/2 -/
theorem muon_difference (g gam : ℝ) (h : gam ≠ 0) :
    g / 2 - (gam - 1) / gam - 1 / gam = (g - 2) / 2 := by
  have : (gam - 1) / gam = 1 - 1 / gam := by rw [sub_div, div_self h]
  rw [this]; ring

theorem muon_frequency :
    (228e3 : ℝ) < 1.1659e-3 * 8.506e8 * 1.45 / (2 * π) ∧
      1.1659e-3 * 8.506e8 * 1.45 / (2 * π) < 230e3 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- α² E_R / (16 h) in GHz -/
def fs : ℝ := 7.29735e-3 ^ 2 * 13.6057 / 16 / 4.135668e-15 / 1e9

theorem fs_value : (10.94 : ℝ) < fs ∧ fs < 10.96 := by
  unfold fs; constructor <;> norm_num

/-- measured 2P₃/₂ – 2P₁/₂ interval of hydrogen in GHz -/
axiom fsExp : ℝ
/-- 10.969 GHz, with our bar ±0.030 -/
axiom fsExp_bar : |fsExp - 10.969| ≤ 0.030

theorem with_thomas_within_error_bar : |fs - 10.969| ≤ 0.030 := by
  have h := fs_value
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem without_thomas_excluded : fsExp ≠ 2 * fs := by
  intro h
  have b := fsExp_bar
  have v := fs_value
  rw [h, abs_le] at b
  linarith [b.2, v.1]

end

end WikiPhysics.ThomasPrecession
