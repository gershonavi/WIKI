import WikiPhysics.Basic

/-!
# The dalton (דלטון (יחידה))

`1 Da = m(¹²C)/12`. Checks of the worked numbers of the article.

* **Experimental axiom**: the atomic mass constant `m_u = 1.66053906892(52) × 10⁻²⁷ kg`
  (CODATA 2022, published one-standard-deviation bar).
* **Theory**: `m_u = m_e / A_r(e)`, from the electron mass (the CODATA 2022 axiom `m_e_bar` of
  `WikiPhysics.Basic`) and the electron relative atomic mass `A_r(e) = 5.485799090441 × 10⁻⁴`
  (CODATA 2022 central value, taken as an exact input here; its relative uncertainty, 1.8 × 10⁻¹¹,
  is far below that of `m_e`). We prove that **every** `m_e` inside its bar gives `m_e/A_r(e)` inside
  the `m_u` bar (`mu_within_error_bar`).
* **Molar mass constant** `M_u = N_A m_u`: between `0.99999999999` and `1.00000000001` × 10⁻³ kg/mol
  is *not* claimed; we prove `M_u` lies in `[1.0000000007, 1.0000000014] g/mol`, i.e. it is no longer
  exactly `1 g/mol` after the 2019 SI (the published value is `1.00000000105(31) g/mol`).
* **Energy equivalent** `m_u c²/e` between `931.4941032` and `931.4941042` MeV (with the bar of `m_u`).
* **Arithmetic**: the ⁴He mass defect from atomic masses
  `2·1.00782503207 + 2·1.00866491595 − 4.00260325413 = 0.03037664191 u` (our quoted values) and its
  energy, between 28.29 and 28.30 MeV; water, `18.0153 Da ≈ 2.9915 × 10⁻²⁶ kg`; the chromosome
  product `249 × 10⁶ × 650 Da ≈ 162 GDa`.
-/

namespace WikiPhysics.DaltonUnit

open WikiPhysics

/-- electron relative atomic mass (CODATA 2022 central value, exact input) -/
def Are : ℝ := 5.485799090441e-4

axiom m_u : ℝ
/-- CODATA 2022: `1.66053906892(52) × 10⁻²⁷ kg`. -/
axiom m_u_bar : (pm 1.66053906892e-27 0.00000000052e-27).mem m_u

/-- the prediction from the electron mass -/
noncomputable def muPred : ℝ := m_e / Are

theorem mu_within_error_bar : (pm 1.66053906892e-27 0.00000000052e-27).mem muPred := by
  obtain ⟨m1, m2⟩ := m_e_bar
  unfold muPred Are pm Bar.mem
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

/-- `M_u = N_A m_u` in g/mol. -/
theorem molar_mass_constant :
    1.0000000007 ≤ NA * m_u * 1e3 ∧ NA * m_u * 1e3 ≤ 1.0000000014 := by
  obtain ⟨m1, m2⟩ := m_u_bar
  unfold NA
  constructor <;> nlinarith

/-- energy equivalent in MeV -/
theorem energy_equivalent :
    931.4941032 ≤ m_u * c ^ 2 / e / 1e6 ∧ m_u * c ^ 2 / e / 1e6 ≤ 931.4941042 := by
  obtain ⟨m1, m2⟩ := m_u_bar
  unfold c e
  constructor
  · rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]; nlinarith

/-- helium-4 mass defect (u) -/
theorem he4_defect :
    2 * (1.00782503207 : ℝ) + 2 * 1.00866491595 - 4.00260325413 = 0.03037664191 := by norm_num

theorem he4_energy : 28.29 < (0.03037664191 : ℝ) * 931.49410372 ∧
    (0.03037664191 : ℝ) * 931.49410372 < 28.30 := by constructor <;> norm_num

theorem water_kg : 2.9915e-26 < (18.0153 : ℝ) * 1.66053906892e-27 ∧
    (18.0153 : ℝ) * 1.66053906892e-27 < 2.9916e-26 := by constructor <;> norm_num

theorem chromosome : (249e6 : ℝ) * 650 = 161.85e9 := by norm_num

/-- a 64 kDa protein has molar mass about 64 kg/mol: `64000 Da · N_A` in kg/mol -/
theorem protein_molar : 63.99 < (64000 : ℝ) * 1.66053906892e-27 * NA ∧
    (64000 : ℝ) * 1.66053906892e-27 * NA < 64.01 := by
  unfold NA; constructor <;> norm_num

end WikiPhysics.DaltonUnit
