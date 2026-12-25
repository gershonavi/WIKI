import WikiPhysics.Basic

/-!
# Polytropic process (תהליך פוליטרופי)

Experimental axiom: the speed of sound in dry air at 20 °C, `c = 343.2 m/s`,
with **our** bar: `c ∈ [343.0, 343.5]`.

Theory: for a polytropic wave `p ∝ ρⁿ`, `c = √(nRT/M)`.
* `laplace_within_error_bar`: Laplace's adiabatic `n = γ = 1.4` gives
  `c ∈ (343.0, 343.5)`;
* `newton_excluded`: Newton's isothermal `n = 1` gives `c < 291`, far outside.

Further checks:
* `heat_capacity`: `C_V − R/(n−1) = C_V (n−γ)/(n−1)` when `R = C_V(γ−1)`;
* `heat_work_ratio`: `Q/W = (γ−n)/(γ−1)`, and `= 0.25` for `n = 1.3, γ = 1.4`;
* `balance_example`: the compression example closes, `5121 − 1280 ≈ 3840`;
* `atmosphere_index`: `1/(1 − 0.0065·287.05/9.80665) ∈ (1.234, 1.236)`.
-/

namespace WikiPhysics.PolytropicProcess

def R : ℝ := 8.314462618
def M : ℝ := 0.0289647
def T : ℝ := 293.15

axiom cMeas : ℝ
axiom cMeas_bounds : 343.0 ≤ cMeas ∧ cMeas ≤ 343.5

noncomputable def cPoly (n : ℝ) : ℝ := Real.sqrt (n * R * T / M)

theorem laplace_bounds : 343.0 < cPoly 1.4 ∧ cPoly 1.4 < 343.5 := by
  unfold cPoly
  have hx : (343.0 : ℝ) ^ 2 < 1.4 * R * T / M ∧ 1.4 * R * T / M < (343.5 : ℝ) ^ 2 := by
    unfold R T M; constructor
    · rw [lt_div_iff₀ (by norm_num)]; norm_num
    · rw [div_lt_iff₀ (by norm_num)]; norm_num
  constructor
  · have := Real.sqrt_lt_sqrt (by norm_num) hx.1
    rwa [Real.sqrt_sq (by norm_num)] at this
  · have := Real.sqrt_lt_sqrt (by unfold R T M; positivity) hx.2
    rwa [Real.sqrt_sq (by norm_num)] at this

theorem laplace_within_error_bar : |cPoly 1.4 - cMeas| ≤ 0.5 := by
  have := laplace_bounds; have := cMeas_bounds
  rw [abs_le]; constructor <;> linarith

theorem newton_excluded : cPoly 1 < 291 ∧ cPoly 1 < cMeas := by
  unfold cPoly
  have hx : 1 * R * T / M < (291 : ℝ) ^ 2 := by
    unfold R T M; rw [div_lt_iff₀ (by norm_num)]; norm_num
  have h := Real.sqrt_lt_sqrt (by unfold R T M; positivity) hx
  rw [Real.sqrt_sq (by norm_num)] at h
  have := cMeas_bounds
  exact ⟨h, by linarith⟩

theorem heat_capacity (Cv γ n : ℝ) (hn : n ≠ 1) :
    Cv - Cv * (γ - 1) / (n - 1) = Cv * (n - γ) / (n - 1) := by
  have : n - 1 ≠ 0 := sub_ne_zero.mpr hn
  field_simp; ring

theorem heat_work_ratio (Cv γ n dT : ℝ) (hn : n ≠ 1) (hγ : γ ≠ 1) (hC : Cv ≠ 0) (hT : dT ≠ 0) :
    (Cv * (n - γ) / (n - 1) * dT) / (-(Cv * (γ - 1)) * dT / (n - 1)) = (γ - n) / (γ - 1) := by
  have h1 : n - 1 ≠ 0 := sub_ne_zero.mpr hn
  have h2 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp; ring

theorem ratio_example : ((1.4 : ℝ) - 1.3) / (1.4 - 1) = 0.25 := by norm_num

theorem balance_example : |(5121 : ℝ) - 1280 - 3840| ≤ 2 := by norm_num [abs_le]

theorem atmosphere_index :
    1.234 < 1 / (1 - 0.0065 * 287.05 / 9.80665 : ℝ) ∧ 1 / (1 - 0.0065 * 287.05 / 9.80665 : ℝ) < 1.236 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.PolytropicProcess
