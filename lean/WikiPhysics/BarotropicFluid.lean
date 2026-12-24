import WikiPhysics.Basic

/-!
# Barotropic fluid — which p(ρ) relation carries sound? (Newton against Laplace)

In a barotropic flow p = p(ρ), and small disturbances travel at c² = dp/dρ.
* isothermal barotropic relation p = ρ R T / M (Newton): c² = R T / M;
* isentropic barotropic relation p ∝ ρ^γ (Laplace): c² = γ R T / M.
Dry air: M = 0.028965 kg/mol, γ = 1.4, T = 273.15 K; R is the exact SI molar gas constant
(`R` from Basic). M and γ are taken as given.

* Experimental axiom: speed of sound in dry air at 0 °C, 331.3 m/s, with *our* bar ± 0.3 m/s
  (precision measurements give 331.29–331.45 m/s, depending on the experiment and on the CO₂
  content assumed).
* `laplace_within`: the isentropic value (≈ 331.32 m/s) lies in the bar.
* `newton_excluded`: the isothermal value (≈ 280.0 m/s) is excluded — the famous 16 % error.
* `scale_height`: for an isothermal barotropic atmosphere at 288.15 K the density falls by e
  over H = RT/(Mg) between 8.43 and 8.44 km.
-/

namespace WikiPhysics.BarotropicFluid

def Mair : ℝ := 0.028965
def gam : ℝ := 1.4
def T0 : ℝ := 273.15

noncomputable def cLaplace : ℝ := Real.sqrt (gam * R * T0 / Mair)
noncomputable def cNewton : ℝ := Real.sqrt (R * T0 / Mair)

def barC : Bar := ⟨331.3 - 0.3, 331.3 + 0.3⟩
axiom c0 : ℝ
axiom c0_measured : barC.mem c0

theorem laplace_within : barC.mem cLaplace := by
  unfold Bar.mem cLaplace barC gam T0 Mair R kB NA
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · apply le_of_lt; rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem newton_excluded : ¬ barC.mem cNewton := by
  unfold Bar.mem cNewton barC T0 Mair R kB NA
  rintro ⟨h, -⟩
  have : Real.sqrt (1.380649e-23 * 6.02214076e23 * 273.15 / 0.028965) < 281 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem scale_height : (8430 : ℝ) < R * 288.15 / (Mair * 9.80665) ∧
    R * 288.15 / (Mair * 9.80665) < 8440 := by
  unfold R kB NA Mair; constructor <;> norm_num

end WikiPhysics.BarotropicFluid
