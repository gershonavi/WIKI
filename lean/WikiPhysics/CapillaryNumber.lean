import WikiPhysics.Basic

/-!
# Capillary number (מספר נימי)

**No experimental axiom.** The capillary number is a definition; the article's numbers
(reservoir flow, film thickness in Landau–Levich–Derjaguin coating, dynamic contact angle,
drop deformation) are evaluations of standard formulas with textbook inputs. The
coefficients 0.94 (LLD), 1.34 (Bretherton) and the Cox–Voinov factor 9 are taken from the
asymptotic theory, not proved here.

Exact checks:
* `ratio_of_stresses`: `(μU/L)/(γ/L) = μU/γ`; `ca_eq_we_div_re`: `Ca = We/Re`;
* `ganglion_criterion`: a trapped oil blob of length `L` is mobilised by a Darcy gradient,
  `μUL/k > 2γ/r ⇔ Ca > 2k/(L r)`, and `ganglion_number`: `2·10⁻¹²/(10⁻³·10⁻⁵) = 2·10⁻⁴`;
* `tanner_exponent`: `R ∝ tᵃ` with `Ṙ ∝ θ³ ∝ R⁻⁹` forces `a − 1 = −9a`, i.e. `a = 1/10`;
* `taylor_equal_viscosity`: Taylor's deformation factor `(19λ+16)/(16λ+16)` is `35/32` at `λ = 1`;
* numbers: reservoir `Ca ∈ (8.8, 8.83)·10⁻⁷`; Cox–Voinov angle `θ ∈ (0.349, 0.351)` rad;
  LLD film `h ∈ (0.18, 0.19)` mm (checked through `h⁶ = 0.94⁶ (γ/ρg)³ Ca⁴`).
-/

namespace WikiPhysics.CapillaryNumber

theorem ratio_of_stresses (μ U L γ : ℝ) (hL : L ≠ 0) (hγ : γ ≠ 0) :
    (μ * U / L) / (γ / L) = μ * U / γ := by
  field_simp

theorem ca_eq_we_div_re (ρ U L γ μ : ℝ) (hρ : ρ ≠ 0) (hU : U ≠ 0) (hL : L ≠ 0) (hγ : γ ≠ 0)
    (hμ : μ ≠ 0) :
    (ρ * U ^ 2 * L / γ) / (ρ * U * L / μ) = μ * U / γ := by
  field_simp
  try ring

theorem ganglion_criterion (μ U L k γ r : ℝ) (hk : 0 < k) (hγ : 0 < γ) (hL : 0 < L) (hr : 0 < r) :
    2 * γ / r < μ * U * L / k ↔ 2 * k / (L * r) < μ * U / γ := by
  rw [div_lt_div_iff₀ hr hk, div_lt_div_iff₀ (by positivity) hγ]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem ganglion_number : 2 * (1e-12:ℝ) / (1e-3 * 1e-5) = 2e-4 := by norm_num

theorem tanner_exponent (a : ℝ) : a - 1 = -9 * a ↔ a = 1 / 10 := by
  constructor
  · intro h; linarith
  · intro h; rw [h]; norm_num

theorem taylor_equal_viscosity : ((19:ℝ) * 1 + 16) / (16 * 1 + 16) = 35 / 32 := by norm_num

/-- Oil, `μ = 5 mPa s`, one foot per day, `γ = 20 mN/m`. -/
theorem reservoir_ca :
    (8.8e-7:ℝ) < 0.005 * (0.3048 / 86400) / 0.02 ∧ 0.005 * (0.3048 / 86400) / 0.02 < (8.83e-7:ℝ) := by
  constructor <;> norm_num

/-- Cox–Voinov, `θ_e = 0`: `θ³ = 9 Ca ln(L/ℓ)` with `Ca = 1·10⁻⁵/0.021`, `ln = 10`. -/
theorem cox_voinov_angle :
    (0.349:ℝ) ^ 3 < 9 * (1 * 1e-5 / 0.021) * 10 ∧ 9 * (1 * 1e-5 / 0.021) * 10 < (0.351:ℝ) ^ 3 := by
  constructor <;> norm_num

/-- LLD film: `h = 0.94 ℓ_c Ca^{2/3}` with silicone oil, checked through sixth powers. -/
theorem lld_film :
    (0.18e-3:ℝ) ^ 6 < 0.94 ^ 6 * (0.021 / (965 * 9.81)) ^ 3 * (0.1 * 0.01 / 0.021) ^ 4 ∧
      0.94 ^ 6 * (0.021 / (965 * 9.81)) ^ 3 * (0.1 * 0.01 / 0.021) ^ 4 < (0.19e-3:ℝ) ^ 6 := by
  constructor <;> norm_num

end WikiPhysics.CapillaryNumber
