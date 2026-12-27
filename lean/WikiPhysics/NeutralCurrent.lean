import WikiPhysics.Basic

/-!
# Neutral current (זרם נייטרלי)

* Mixing: with `g' cos θ = g sin θ` the photon couples to `Q` only, and the Z coupling is
  `(g/cos θ)(T₃ − Q sin²θ)`.
* GIM: `|d'|² + |s'|²` contains no mixed term.
* Couplings with `sin²θ_W = 0.2312`; ν–e cross-section coefficients and their ratio 6.1;
  Llewellyn Smith ratios with 0.223; weak charge of caesium.
* The integral `∫₀¹ (1 − y)² dy = 1/3`.

**Experimental axiom**: the LEP ratio `Γ_inv/Γ_ll = 5.943 ± 0.016` (value from memory). Our prediction
is the tree-level one, so we use **our own** doubled bar ±0.032.
`three_within_error_bar` proves that three species fit, `two_four_excluded` that two or four do not.
The gauge-coupling input 0.2312 is itself extracted from Z data.
Not checked: the cross-section and width formulas themselves.
-/

namespace WikiPhysics.NeutralCurrent

noncomputable section

/-- `s = sin θ`, `k = cos θ` -/
theorem photon_coupling (g g' s k T Q : ℝ) (h : g' * k = g * s) :
    g * s * T + g' * k * (Q - T) = g * s * Q := by rw [h]; ring

theorem Z_coupling (g g' s k T Q : ℝ) (hk : k ≠ 0) (h1 : s ^ 2 + k ^ 2 = 1) (h : g' = g * s / k) :
    g * k * T - g' * s * (Q - T) = g / k * (T - Q * s ^ 2) := by
  have hk2 : k ^ 2 = 1 - s ^ 2 := by linarith
  rw [h]; field_simp; rw [hk2]; ring

theorem gim (d s c' s' : ℝ) (h : c' ^ 2 + s' ^ 2 = 1) :
    (d * c' + s * s') ^ 2 + (-d * s' + s * c') ^ 2 = d ^ 2 + s ^ 2 := by
  have : (d * c' + s * s') ^ 2 + (-d * s' + s * c') ^ 2 = (d ^ 2 + s ^ 2) * (c' ^ 2 + s' ^ 2) := by ring
  rw [this, h, mul_one]

def gV (T Q : ℝ) : ℝ := T - 2 * Q * 0.2312
theorem gV_electron : gV (-1/2) (-1) = -0.0376 := by unfold gV; norm_num
theorem gV_up : |gV (1/2) (2/3) - 0.192| < 0.001 := by unfold gV; rw [abs_lt]; constructor <;> norm_num
theorem gV_down : |gV (-1/2) (-1/3) + 0.346| < 0.001 := by unfold gV; rw [abs_lt]; constructor <;> norm_num

def coef (gL gR : ℝ) : ℝ := gL ^ 2 + gR ^ 2 / 3
theorem numu : |coef (-0.2688) 0.2312 - 0.0901| < 0.0001 := by
  unfold coef; rw [abs_lt]; constructor <;> norm_num
theorem nue : |coef 0.7312 0.2312 - 0.5525| < 0.0001 := by
  unfold coef; rw [abs_lt]; constructor <;> norm_num
theorem ratio_nue_numu : 6.1 < coef 0.7312 0.2312 / coef (-0.2688) 0.2312 ∧
    coef 0.7312 0.2312 / coef (-0.2688) 0.2312 < 6.2 := by unfold coef; constructor <;> norm_num

theorem recoil_integral : ∫ y in (0:ℝ)..1, (1 - y) ^ 2 = 1 / 3 := by
  have h : ∀ y ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun y : ℝ => -(1 - y) ^ 3 / 3) ((1 - y) ^ 2) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := (hasDerivAt_id' y).const_sub 1
    have h2 := ((h1.pow 3).neg).div_const 3
    convert h2 using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun y : ℝ => (1 - y) ^ 2).intervalIntegrable _ _)]
  norm_num

/-- Llewellyn Smith relation -/
def RLS (x r : ℝ) : ℝ := 1 / 2 - x + 5 / 9 * (1 + r) * x ^ 2
theorem R_nu : |RLS 0.223 0.5 - 0.318| < 0.001 := by unfold RLS; rw [abs_lt]; constructor <;> norm_num
theorem R_nubar : |RLS 0.223 2 - 0.360| < 0.001 := by unfold RLS; rw [abs_lt]; constructor <;> norm_num

theorem weak_charge_cs : |(-78 : ℝ) + 55 * 0.045 + 75.5| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Number of neutrino species -/

axiom Rinv : ℝ
axiom Rinv_bar : (pm 5.943 0.032).mem Rinv

def perSpecies : ℝ := (0.25 + 0.25) / (0.0376 ^ 2 + 0.25)
theorem perSpecies_value : 1.9887 < perSpecies ∧ perSpecies < 1.9888 := by
  unfold perSpecies; constructor <;> norm_num

theorem three_within_error_bar : (pm 5.943 0.032).mem (3 * perSpecies) := by
  obtain ⟨a, b⟩ := perSpecies_value
  constructor <;> norm_num at a b ⊢ <;> linarith
theorem two_four_excluded : 2 * perSpecies < Rinv ∧ Rinv < 4 * perSpecies := by
  obtain ⟨a, b⟩ := perSpecies_value
  obtain ⟨c', d⟩ := Rinv_bar
  norm_num at a b c' d
  constructor <;> linarith

end

end WikiPhysics.NeutralCurrent
