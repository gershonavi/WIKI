import WikiPhysics.Basic

/-!
# Plutonium-239 (פלוטוניום-239)

**Experimental axiom**: the energy of the main α line, `5156.59 ± 0.14 keV` (published calibration value).
Theory: `Q` from the atomic masses (AME 2020, used as plain numbers) shared between the products in inverse
ratio to their masses; the result is proved to lie inside the bar.
A second axiom is the half-life, `24110 ± 30` years; the specific activity and decay heat follow from it.

Also checked: neutron separation energies, the sums in the fission energy table, energy per kilogram, the
production chain after 12 days, `η` for thermal neutrons, volume and mass of the bare critical sphere.
The fission barriers, cross sections and dose coefficient are rounded tabulated numbers.
-/

namespace WikiPhysics.Plutonium239

open Real

noncomputable section

def u : ℝ := 931.49410
/-! ## Alpha decay -/

axiom Ealpha : ℝ
/-- keV -/
axiom Ealpha_bar : (pm 5156.59 0.14).mem Ealpha
def Q : ℝ := (239.0521634 - 235.0439299 - 4.0026033) * u * 1000
def Eth : ℝ := Q * (235.0439299 / (235.0439299 + 4.0026033))
theorem Q_value : |Q - 5244.5| < 0.1 := by unfold Q u; rw [abs_lt]; constructor <;> norm_num
theorem alpha_within_error_bar : (pm 5156.59 0.14).mem Eth := by
  unfold Eth Q u
  constructor
  · show (5156.59 : ℝ) - 0.14 ≤ _
    norm_num
  · show _ ≤ (5156.59 : ℝ) + 0.14
    norm_num
/-- equal and opposite momenta: `E₁ m₁ = E₂ m₂` gives the share `m₂/(m₁+m₂)` -/
theorem share (E1 E2 m1 m2 Q : ℝ) (hm : m1 + m2 ≠ 0) (hp : E1 * m1 = E2 * m2) (hs : E1 + E2 = Q) :
    E1 = Q * (m2 / (m1 + m2)) := by
  rw [← hs]; field_simp; linarith

/-! ## Activity -/

axiom halfLife : ℝ
/-- years -/
axiom halfLife_bar : (pm 24110 30).mem halfLife
/-- decays per second in one kilogram -/
def activity (T : ℝ) : ℝ := NA / 0.2390521634 * Real.log 2 / (T * 31557600)
theorem activity_value : 2.28e12 < activity halfLife ∧ activity halfLife < 2.31e12 := by
  have h1 := halfLife_bar.1; have h2 := halfLife_bar.2
  norm_num at h1 h2
  have l1 := Real.log_two_gt_d9; have l2 := Real.log_two_lt_d9
  norm_num at l1 l2
  have hp : 0 < halfLife * 31557600 := by linarith
  unfold activity NA
  constructor
  · rw [lt_div_iff₀ hp]
    have a : (2.28e12 : ℝ) * (halfLife * 31557600) ≤ 2.28e12 * (24140 * 31557600) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith
    have b : (6.02214076e23 / 0.2390521634 : ℝ) * 0.6931471 < 6.02214076e23 / 0.2390521634 * Real.log 2 := by
      apply mul_lt_mul_of_pos_left _ (by norm_num); linarith
    have c : (2.28e12 : ℝ) * (24140 * 31557600) < 6.02214076e23 / 0.2390521634 * 0.6931471 := by norm_num
    linarith
  · rw [div_lt_iff₀ hp]
    have a : (2.31e12 : ℝ) * (24080 * 31557600) ≤ 2.31e12 * (halfLife * 31557600) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith
    have b : (6.02214076e23 / 0.2390521634 : ℝ) * Real.log 2 < 6.02214076e23 / 0.2390521634 * 0.6931472 := by
      apply mul_lt_mul_of_pos_left _ (by norm_num); linarith
    have c : (6.02214076e23 / 0.2390521634 : ℝ) * 0.6931472 < 2.31e12 * (24080 * 31557600) := by norm_num
    linarith
theorem decay_heat : |(2.295e12 : ℝ) * 5.2445 * 1.602177e-13 - 1.93| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num
theorem ten_half_lives : (1 / 2 : ℝ) ^ 10 < 1 / 1000 ∧ (10 : ℝ) * 24110 = 241100 := by norm_num

/-! ## Why it fissions -/

def SnPu : ℝ := (239.0521634 + 1.0086649 - 240.0538136) * u
def SnU : ℝ := (238.0507882 + 1.0086649 - 239.0542935) * u
theorem Sn_values : |SnPu - 6.534| < 0.001 ∧ |SnU - 4.806| < 0.001 := by
  unfold SnPu SnU u; constructor <;> rw [abs_lt] <;> constructor <;> norm_num
theorem fissile : 6.0 < SnPu ∧ SnU < 6.3 ∧ 1.4 < 6.3 - SnU := by
  unfold SnPu SnU u; refine ⟨?_, ?_, ?_⟩ <;> norm_num
theorem neutron_parity : Odd (239 - 94) ∧ Odd (235 - 92) ∧ Even (238 - 92) := by decide

/-! ## Energy -/

theorem table_sums : (175.8 : ℝ) + 5.9 + 7.8 = 189.5 ∧ (5.3 : ℝ) + 7.1 + 5.2 = 17.6 ∧
    (189.5 : ℝ) + 17.6 = 207.1 ∧ (207.1 : ℝ) - 7.1 + 11.5 = 211.5 := by norm_num
theorem delayed_share : |((5.3 : ℝ) + 5.2) / 211.5 - 0.05| < 0.001 := by rw [abs_lt]; constructor <;> norm_num
def perKg : ℝ := 207.1 * 1.602177e-13 * 6.02214e23 / 0.239052
theorem perKg_value : |perKg - 8.36e13| < 0.01e13 := by unfold perKg; rw [abs_lt]; constructor <;> norm_num
theorem perKg_GWh : |perKg / 3.6e12 - 23.2| < 0.1 := by unfold perKg; rw [abs_lt]; constructor <;> norm_num
theorem coal : |perKg / 24e6 / 1000 - 3483| < 1 := by unfold perKg; rw [abs_lt]; constructor <;> norm_num
theorem nagasaki : |(21000 : ℝ) * 4.184e9 / perKg - 1.05| < 0.01 := by
  unfold perKg; rw [abs_lt]; constructor <;> norm_num

/-! ## Production and breeding -/

/-- after 12 days = 5.1 half-lives of ²³⁹Np less than 1/32 is left -/
theorem neptunium : (5 : ℝ) * 2.356 < 12 ∧ (1 / 2 : ℝ) ^ 5 < 0.0313 := by norm_num
theorem capture_share : |(271 : ℝ) / (748 + 271) - 0.27| < 0.005 := by rw [abs_lt]; constructor <;> norm_num
def eta : ℝ := 2.88 * 748 / (748 + 271)
theorem eta_value : |eta - 2.11| < 0.01 ∧ 2 < eta := by
  unfold eta; exact ⟨by rw [abs_lt]; constructor <;> norm_num, by norm_num⟩

/-- the bare sphere: radius 5.1 cm, 19.8 g/cm³ -/
theorem sphere : 10.9 < 4 / 3 * π * 5.1 ^ 3 * 19.8 / 1000 ∧ 4 / 3 * π * 5.1 ^ 3 * 19.8 / 1000 < 11.1 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  constructor <;> norm_num <;> linarith
theorem inhaled_microgram : |(2300 : ℝ) * 5e-5 - 0.115| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.Plutonium239
