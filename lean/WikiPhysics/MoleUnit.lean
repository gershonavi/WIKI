import WikiPhysics.Basic

/-!
# Mole (unit) (מול (יחידה))

Exact SI definitions (since 20 May 2019): `N_A = 6.02214076e23 /mol`, `h`, `c`, `k_B`.

Checks:
* `femtomole`: 1 fmol = 602 214 076 entities exactly; `yoctomole`: 1 ymol = 0.602214076 entity;
* `lbmol`: 1 lb-mol = 453.59237 mol (by the definition of the pound) and
  `453.59237 · N_A ∈ (2.7315, 2.7316)×10²⁶`;
* `water_litre`: `1000/18.015 ∈ (55.50, 55.51)` mol and `· N_A ∈ (3.342, 3.343)×10²⁵` molecules;
* `molar_volume_stp`: `R · 273.15/101325 ∈ (0.022413, 0.022414)` m³/mol with `R = N_A k_B`;
* `photon_mole`: `N_A h c/(500 nm) ∈ (239.2, 239.3)` kJ/mol;
* `saline`: `9/58.44 ∈ (0.1540, 0.1541)` mol/L; `methane_co2`: burning 1 kg CH₄ (16.043 g/mol)
  gives `1000/16.043 · 44.009 ∈ (2743, 2744)` g CO₂;
* `xrcd_avogadro`: `8 M/(ρ a³)` for natural silicon (`M = 28.0855 g/mol`, `ρ = 2.3290 g/cm³`,
  `a = 543.1020511 pm`) lies in `(6.022, 6.023)×10²³` /mol — the X-ray crystal density method;
* `mgbr2_atoms`: one mole of MgBr₂ contains `3 N_A` atoms.

Experiment (one axiom):
* `Mu`: the molar mass constant after 2019, CODATA 2018 value
  `0.99999999965(30)×10⁻³ kg/mol` (published bar, quoted from memory).
  `Mu_within_ppb`: the pre-2019 exact value `10⁻³ kg/mol` is within one part in 10⁹ of it.
-/

namespace WikiPhysics.MoleUnit

noncomputable section

def NA : ℝ := 6.02214076e23
def kB : ℝ := 1.380649e-23
def hP : ℝ := 6.62607015e-34
def cL : ℝ := 299792458

theorem femtomole : 1e-15 * NA = 602214076 := by unfold NA; norm_num

theorem yoctomole : 1e-24 * NA = 0.602214076 := by unfold NA; norm_num

theorem lbmol : (2.7315e26 : ℝ) < 453.59237 * NA ∧ 453.59237 * NA < 2.7316e26 := by
  unfold NA; norm_num

theorem water_litre : (55.50 : ℝ) < 1000 / 18.015 ∧ (1000 : ℝ) / 18.015 < 55.51 ∧
    (3.342e25 : ℝ) < 1000 / 18.015 * NA ∧ 1000 / 18.015 * NA < 3.343e25 := by
  unfold NA; norm_num

theorem molar_volume_stp : (0.022413 : ℝ) < NA * kB * 273.15 / 101325 ∧
    NA * kB * 273.15 / 101325 < 0.022414 := by
  unfold NA kB; norm_num

theorem photon_mole : (239.2e3 : ℝ) < NA * hP * cL / 500e-9 ∧ NA * hP * cL / 500e-9 < 239.3e3 := by
  unfold NA hP cL; norm_num

theorem saline : (0.1540 : ℝ) < 9 / 58.44 ∧ (9 : ℝ) / 58.44 < 0.1541 := by norm_num

theorem methane_co2 : (2743 : ℝ) < 1000 / 16.043 * 44.009 ∧ (1000 : ℝ) / 16.043 * 44.009 < 2744 := by
  norm_num

theorem xrcd_avogadro : (6.022e23 : ℝ) < 8 * 28.0855 / (2.3290 * (5.431020511e-8) ^ 3) ∧
    8 * 28.0855 / (2.3290 * (5.431020511e-8 : ℝ) ^ 3) < 6.023e23 := by
  norm_num

theorem mgbr2_atoms (n : ℝ) : n * (1 + 2) * NA = 3 * (n * NA) := by ring

/-- Molar mass constant, kg/mol (CODATA 2018). -/
axiom Mu : ℝ
axiom Mu_bar : (0.99999999935e-3 : ℝ) ≤ Mu ∧ Mu ≤ 0.99999999995e-3

theorem Mu_within_ppb : |Mu - 1e-3| < 1e-9 * 1e-3 := by
  have := Mu_bar
  rw [abs_lt]; constructor <;> linarith

end

end WikiPhysics.MoleUnit
