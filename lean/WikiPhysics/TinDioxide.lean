import WikiPhysics.Basic

/-!
# Tin dioxide, SnO₂ (בדיל דו-חמצני)

* **Measured values (axioms).** The lattice constants of cassiterite,
  `a = 4.7382(4) Å` and `c = 3.1871(1) Å` (published one-sigma bars, as quoted in the
  English Wikipedia article on cassiterite), and the specific gravity of the mineral,
  quoted there as the range `6.98–7.1`; that range is used as the bar.
* **Theory vs experiment.** The X-ray density of the rutile cell with `Z = 2` formula units,
  `ρ = Z M / (N_A a² c)`, lies in `(6.99, 7.00) g/cm³` for every `a, c` inside their bars
  (`xray_density_bounds`), hence inside the measured range (`xray_density_within_error_bar`).
  The same bound shows that the value `6.85 g/cm³` (quoted in some data tables) is below the
  X-ray density by more than 0.1 g/cm³ (`density_685_excluded`).
* **Exact checks.** Pauling's electrostatic valence rule for the 6:3 rutile coordination;
  the reaction enthalpies of the article from tabulated formation enthalpies
  (`−577.6, −393.5, −110.5 kJ/mol`, used as given numbers) and the crossover temperatures
  `ΔH/ΔS` of the two carbon reductions; the heat released per kilogram of burnt tin.
* **Numbers.** The absorption-edge wavelength `hc/E_g` for `E_g = 3.6 eV`; the Drude
  conductivity, resistivity and sheet resistance of a film with `n = 5·10²⁰ cm⁻³`,
  `μ = 20 cm²/(V s)`, `t = 500 nm`; the screened plasma frequency and plasma wavelength for
  `ε_∞ = 4`, `m* = 0.3 m_e`; the Debye length and the depletion width of a sensor grain;
  the Fresnel reflectance of a SnO₂–glaze interface.
* **Not checked.** The band gap 3.6 eV, the effective mass 0.3 mₑ, ε_∞ = 4, the static
  permittivity 10 and the barrier heights are model inputs (approximate literature values, no
  bar); the tabulated entropies are given numbers; the conductance ratio `exp(ΔV/kT)` and the
  Burstein–Moss estimate are not checked.
-/

namespace WikiPhysics.TinDioxide
open WikiPhysics

noncomputable section

/-! ## Structure and density -/

/-- Molar mass of SnO₂ in g/mol: Sn 118.710 plus two O at 15.999. -/
def M : ℝ := 118.710 + 2 * 15.999

lemma M_val : M = 150.708 := by unfold M; norm_num

/-- X-ray density in g/cm³ of a rutile cell with `Z = 2`, lattice constants in Å. -/
def rhoX (a cc : ℝ) : ℝ := 2 * M / (NA * (a ^ 2 * cc) * 1e-24)

/-- Lattice constant `a` of cassiterite, Å. -/
axiom a_meas : ℝ
/-- `a = 4.7382 ± 0.0004 Å` (published bar). -/
axiom a_meas_bar : (pm 4.7382 0.0004).mem a_meas
/-- Lattice constant `c` of cassiterite, Å. -/
axiom c_meas : ℝ
/-- `c = 3.1871 ± 0.0001 Å` (published bar). -/
axiom c_meas_bar : (pm 3.1871 0.0001).mem c_meas
/-- Specific gravity of cassiterite. -/
axiom sg_meas : ℝ
/-- Quoted range `6.98–7.1`. -/
axiom sg_meas_bar : (⟨6.98, 7.1⟩ : Bar).mem sg_meas

lemma vol_bounds : 71.53 < a_meas ^ 2 * c_meas ∧ a_meas ^ 2 * c_meas < 71.58 := by
  have ha := a_meas_bar
  have hc := c_meas_bar
  unfold pm Bar.mem at ha hc
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hc1, hc2⟩ := hc
  norm_num at ha1 ha2 hc1 hc2
  have hA1 : (4.7378 : ℝ) ^ 2 ≤ a_meas ^ 2 := by nlinarith
  have hA2 : a_meas ^ 2 ≤ (4.7386 : ℝ) ^ 2 := by nlinarith
  have p1 := mul_le_mul hA1 hc1 (by norm_num) (by positivity)
  have p2 := mul_le_mul hA2 hc2 (by positivity) (by positivity)
  norm_num at p1 p2
  constructor <;> linarith

theorem xray_density_bounds :
    6.99 < rhoX a_meas c_meas ∧ rhoX a_meas c_meas < 7.00 := by
  obtain ⟨v1, v2⟩ := vol_bounds
  generalize hV : a_meas ^ 2 * c_meas = V at v1 v2
  have hpos : 0 < NA * V * 1e-24 := by unfold NA; positivity
  unfold rhoX
  rw [hV]
  constructor
  · rw [lt_div_iff₀ hpos]; unfold NA M; nlinarith
  · rw [div_lt_iff₀ hpos]; unfold NA M; nlinarith

theorem xray_density_within_error_bar : (⟨6.98, 7.1⟩ : Bar).mem (rhoX a_meas c_meas) := by
  obtain ⟨a, b⟩ := xray_density_bounds
  unfold Bar.mem; constructor <;> linarith

/-- The table value 6.85 g/cm³ lies more than 0.1 g/cm³ below the X-ray density. -/
theorem density_685_excluded : 6.85 + 0.1 < rhoX a_meas c_meas := by
  obtain ⟨a, _⟩ := xray_density_bounds
  linarith

/-- Pauling's rule: Sn⁴⁺ spreads charge 4 over 6 bonds, each O²⁻ receives 3 of them. -/
theorem pauling_rutile : (3 : ℝ) * (4 / 6) = 2 := by norm_num

/-- Stoichiometry of the cell: 8 corners × 1/8 + 1 centre = 2 Sn; 4 faces × 1/2 + 2 inside = 4 O. -/
theorem cell_count : (8 : ℝ) * (1 / 8) + 1 = 2 ∧ (4 : ℝ) * (1 / 2) + 2 = 4 := by norm_num

/-! ## Thermochemistry (formation enthalpies in kJ/mol, entropies in J/(mol K)) -/

def dHf_SnO2 : ℝ := -577.6
def dHf_CO2 : ℝ := -393.5
def dHf_CO : ℝ := -110.5

/-- SnO₂ + 2 CO → Sn + 2 CO₂. -/
theorem dH_CO_reduction : 2 * dHf_CO2 - dHf_SnO2 - 2 * dHf_CO = 11.6 := by
  unfold dHf_CO2 dHf_SnO2 dHf_CO; norm_num

/-- SnO₂ + 2 C → Sn + 2 CO. -/
theorem dH_C_to_CO : 2 * dHf_CO - dHf_SnO2 = 356.6 := by
  unfold dHf_CO dHf_SnO2; norm_num

/-- SnO₂ + C → Sn + CO₂. -/
theorem dH_C_to_CO2 : dHf_CO2 - dHf_SnO2 = 184.1 := by
  unfold dHf_CO2 dHf_SnO2; norm_num

theorem dS_C_to_CO : (51.2 : ℝ) + 2 * 197.7 - 49.0 - 2 * 5.7 = 386.2 := by norm_num
theorem dS_C_to_CO2 : (51.2 : ℝ) + 213.8 - 49.0 - 5.7 = 210.3 := by norm_num

theorem crossover_CO : 923 < (356600 : ℝ) / 386.2 ∧ (356600 : ℝ) / 386.2 < 924 := by
  constructor <;> norm_num
theorem crossover_CO2 : 875 < (184100 : ℝ) / 210.3 ∧ (184100 : ℝ) / 210.3 < 876 := by
  constructor <;> norm_num

/-- Heat from burning 1 kg of tin (M(Sn) = 0.11871 kg/mol): about 4866 kJ. -/
theorem heat_per_kg : 4865 < (577.6 : ℝ) / 0.11871 ∧ (577.6 : ℝ) / 0.11871 < 4866 := by
  constructor <;> norm_num

/-! ## Electronic and optical numbers -/

/-- Absorption-edge wavelength in nm for E_g = 3.6 eV. -/
theorem gap_wavelength : 344 < h * c / (e * 3.6) * 1e9 ∧ h * c / (e * 3.6) * 1e9 < 345 := by
  unfold h c e; constructor <;> norm_num

/-- Drude conductivity σ = n e μ in S/m for n = 5·10²⁶ m⁻³, μ = 2·10⁻³ m²/(V s). -/
def sigma : ℝ := 5e26 * e * 2e-3

theorem sigma_val : 160200 < sigma ∧ sigma < 160300 := by
  unfold sigma e; constructor <;> norm_num

/-- Sheet resistance 1/(σ t) in ohms for t = 500 nm. -/
theorem sheet_resistance : 12.4 < 1 / (sigma * 500e-9) ∧ 1 / (sigma * 500e-9) < 12.5 := by
  unfold sigma e; constructor <;> norm_num

/-- Vacuum permittivity, CODATA 2022 central value (F/m). -/
def eps0 : ℝ := 8.8541878188e-12
/-- Effective mass 0.3 mₑ (mₑ at its CODATA central value), kg. -/
def mstar : ℝ := 0.3 * 9.1093837139e-31

/-- Screened plasma frequency squared (rad²/s²), n = 5·10²⁶ m⁻³, ε_∞ = 4. -/
def wp2 : ℝ := 5e26 * e ^ 2 / (eps0 * 4 * mstar)

theorem wp2_val : 1.32e30 < wp2 ∧ wp2 < 1.33e30 := by
  unfold wp2 e eps0 mstar; constructor <;> norm_num

lemma pi_sq_bounds : 9.8690 < Real.pi ^ 2 ∧ Real.pi ^ 2 < 9.8697 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- Plasma wavelength 2πc/ω_p between 1.63 and 1.64 μm. -/
theorem plasma_wavelength :
    1.63e-6 < Real.sqrt (4 * Real.pi ^ 2 * c ^ 2 / wp2) ∧
      Real.sqrt (4 * Real.pi ^ 2 * c ^ 2 / wp2) < 1.64e-6 := by
  obtain ⟨p1, p2⟩ := pi_sq_bounds
  have hw : 0 < wp2 := by unfold wp2 e eps0 mstar; norm_num
  have hwv : wp2 = 5e26 * e ^ 2 / (eps0 * 4 * mstar) := rfl
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hw]
    rw [hwv]; unfold e eps0 mstar c; norm_num; nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hw]
    rw [hwv]; unfold e eps0 mstar c; norm_num; nlinarith

/-- Debye length squared (m²) at 573 K, ε = 10, n = 10²⁴ m⁻³. -/
def LD2 : ℝ := 10 * eps0 * kB * 573 / (e ^ 2 * 1e24)

theorem debye_length : (5.2e-9 : ℝ) ^ 2 < LD2 ∧ LD2 < (5.24e-9 : ℝ) ^ 2 := by
  unfold LD2 eps0 kB e; constructor <;> norm_num

/-- Depletion width squared W² = L_D² · 2eV_s/(k_B T) with V_s = 0.5 V: W between 23.4 and 23.6 nm. -/
theorem depletion_width :
    (23.4e-9 : ℝ) ^ 2 < LD2 * (2 * e * 0.5 / (kB * 573)) ∧
      LD2 * (2 * e * 0.5 / (kB * 573)) < (23.6e-9 : ℝ) ^ 2 := by
  unfold LD2 eps0 kB e; constructor <;> norm_num

/-- Normal-incidence reflectance of an interface n = 2.0 | n = 1.5. -/
theorem fresnel_glaze : ((2.0 - 1.5 : ℝ) / (2.0 + 1.5)) ^ 2 = 1 / 49 := by norm_num

end

end WikiPhysics.TinDioxide
