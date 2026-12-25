import WikiPhysics.Basic

/-!
# Conduction electrons (אלקטרוני הולכה)

Experimental axiom: the electronic specific-heat coefficient of copper,
`γ = 0.695 mJ/(mol K²)` (standard tabulated value, e.g. Kittel), with **our** bar
`± 0.010`.

Theory: free-electron (Sommerfeld) `γ = (π²/2) R / T_F`, with `R = N_A k_B`
(exact SI) and `T_F = 81 748 K` for copper taken as input from
`n = ρ N_A / A`. Checks:
* `gamma_free_bounds`: the free-electron value lies in `[0.501, 0.503]` mJ;
* `free_electron_excluded`: it is **outside** the experimental bar;
* `effective_mass_within_error_bar`: with the thermal mass `m*/m = 1.38`, the
  value `1.38 · γ_free` is inside the bar;
* `drift_velocity`, `hall_coefficient`: `1/(n e)` for `n = 8.491e28 m⁻³`
  gives `7.35e-11 m³/C`, the drift speed at `1 A/mm²` is `7.35e-5 m/s`.
-/

namespace WikiPhysics.ConductionElectrons

/-- Exact SI constants. -/
def NA : ℝ := 6.02214076e23
def kB : ℝ := 1.380649e-23
def e : ℝ := 1.602176634e-19

/-- Molar gas constant (exact). -/
def R : ℝ := NA * kB

/-- Copper Fermi temperature (K), from the free-electron density. -/
def TF : ℝ := 81748

/-- Free-electron Sommerfeld coefficient in mJ/(mol K²). -/
noncomputable def gammaFree : ℝ := Real.pi ^ 2 / 2 * R / TF * 1000

/-- Measured copper γ (mJ/(mol K²)), with our ±0.010 bar. -/
axiom gamma_meas : ℝ
axiom gamma_meas_bounds : 0.685 ≤ gamma_meas ∧ gamma_meas ≤ 0.705

theorem gamma_free_bounds : 0.501 < gammaFree ∧ gammaFree < 0.503 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have h1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have h2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  unfold gammaFree R NA kB TF
  constructor <;> nlinarith

theorem free_electron_excluded : gammaFree < gamma_meas := by
  have := gamma_free_bounds; have := gamma_meas_bounds; linarith

theorem effective_mass_within_error_bar :
    |1.38 * gammaFree - 0.695| ≤ 0.010 := by
  have := gamma_free_bounds
  rw [abs_le]; constructor <;> linarith

def n : ℝ := 8.491e28

theorem hall_coefficient : 7.34e-11 < 1 / (n * e) ∧ 1 / (n * e) < 7.36e-11 := by
  unfold n e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem drift_velocity : 7.34e-5 < 1e6 / (n * e) ∧ 1e6 / (n * e) < 7.36e-5 := by
  unfold n e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.ConductionElectrons
