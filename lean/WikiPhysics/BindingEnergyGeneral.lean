import WikiPhysics.Basic

/-!
# אנרגיית קשר (פיזיקה) — binding energies across scales

* gravitational binding energy per atom of a uniform hydrogen sphere, `(3/5) G M m_H / R`,
  for the mass and radius of the Earth (≈ 0.392 eV) and of the Sun (≈ 1196 eV);
* the helium atom: 24.587 + 54.418 = 79.005 eV;
* the deuteron mass defect `m_p + m_n − m_d ≈ 0.0023882 u ≈ 2.2246 MeV`, i.e. 1.112 MeV per nucleon;
* the hydrogen-like estimate `13.606 Z²` eV for the innermost electron (Cu, U);
* the proton mass not carried by the quark masses (≈ 929 MeV, ≈ 99%).
-/

namespace WikiPhysics.BindingEnergyGeneral
open WikiPhysics

/-- Standard gravitational parameters (m³/s²), radii (m), and the hydrogen-atom mass (kg). -/
def GM_earth : ℝ := 3.986004418e14
def R_earth : ℝ := 6.371e6
def GM_sun : ℝ := 1.32712440018e20
def R_sun : ℝ := 6.957e8
def m_H : ℝ := 1.6735575e-27

/-- Uniform sphere: `U = (3/5) G M² / R`; per atom (M / m_H atoms): `(3/5) G M m_H / R`, in eV. -/
theorem grav_earth : 0.391 < 3 / 5 * GM_earth * m_H / R_earth / e ∧
    3 / 5 * GM_earth * m_H / R_earth / e < 0.393 := by
  unfold GM_earth m_H R_earth e
  constructor <;> norm_num

theorem grav_sun : 1195 < 3 / 5 * GM_sun * m_H / R_sun / e ∧
    3 / 5 * GM_sun * m_H / R_sun / e < 1197 := by
  unfold GM_sun m_H R_sun e
  constructor <;> norm_num

/-- Helium: first plus second ionisation energy. -/
theorem helium : (24.587 : ℝ) + 54.418 = 79.005 := by norm_num

/-! ### The deuteron -/

/-- CODATA nuclear masses in u (measured; uncertainties far below the digits used). -/
def m_p : ℝ := 1.007276466621
def m_n : ℝ := 1.00866491595
def m_d : ℝ := 2.013553212745
/-- 1 u c² in MeV. -/
def u_MeV : ℝ := 931.49410242

theorem deuteron_defect : 0.00238816 < m_p + m_n - m_d ∧ m_p + m_n - m_d < 0.00238818 := by
  unfold m_p m_n m_d
  constructor <;> norm_num

theorem deuteron_binding : 2.224564 < (m_p + m_n - m_d) * u_MeV ∧ (m_p + m_n - m_d) * u_MeV < 2.224568 := by
  unfold m_p m_n m_d u_MeV
  constructor <;> norm_num

/-- Measured deuteron binding energy (MeV), with its error bar. -/
axiom B_d : ℝ
axiom B_d_bar : (pm 2.224566 0.000001).mem B_d

/-- The mass-defect computation reproduces the measured binding energy within 0.0001 MeV. -/
theorem deuteron_within_error_bar : |(m_p + m_n - m_d) * u_MeV - B_d| < 0.0001 := by
  obtain ⟨a, b⟩ := deuteron_binding
  obtain ⟨c, d⟩ := B_d_bar
  simp only [pm] at c d
  rw [abs_lt]; constructor <;> linarith

theorem deuteron_per_nucleon : 1.1122 < (2.224566 : ℝ) / 2 ∧ (2.224566 : ℝ) / 2 < 1.1123 := by
  constructor <;> norm_num

/-! ### Innermost electrons -/

/-- Hydrogen-like estimate `Ry · Z²` with `Ry = 13.606 eV`: copper (Z = 29) gives 11.44 keV
(the measured last ionisation energy, 11.568 keV, is 1% higher because of relativity),
and uranium (Z = 92) gives 115.2 keV (K edge 115.6 keV). -/
theorem cu_estimate : (13.606 : ℝ) * 29 ^ 2 = 11442.646 := by norm_num
theorem u_estimate : 115100 < (13.606 : ℝ) * 92 ^ 2 ∧ (13.606 : ℝ) * 92 ^ 2 < 115200 := by
  constructor <;> norm_num
theorem cu_relative : 0.010 < ((11567.617 : ℝ) - 11442.646) / 11442.646 ∧
    ((11567.617 : ℝ) - 11442.646) / 11442.646 < 0.011 := by
  constructor <;> norm_num

/-! ### The proton -/

/-- With PDG current-quark masses `m_u = 2.16`, `m_d = 4.70` MeV, the proton (uud, 938.272 MeV)
has 929.25 MeV not accounted for by quark masses — over 99% of its mass. -/
theorem proton_qcd : (938.272 : ℝ) - (2 * 2.16 + 4.70) = 929.252 ∧
    0.99 < (929.252 : ℝ) / 938.272 := by
  constructor <;> norm_num

/-- Neutron (udd, 939.565 MeV): 928.005 MeV. -/
theorem neutron_qcd : (939.565 : ℝ) - (2.16 + 2 * 4.70) = 928.005 := by norm_num

end WikiPhysics.BindingEnergyGeneral
