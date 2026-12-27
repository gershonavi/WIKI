import WikiPhysics.Basic

/-!
# Mass–energy equivalence (שקילות מסה-אנרגיה)

* **Measured value (axiom; the bar is ours).** The binding energy of the deuteron, measured
  from the energy of the γ ray emitted in neutron capture by hydrogen, `B_d ≈ 2.224566 MeV`.
  It is an axiom in the interval `2.224566 ± 0.000010 MeV`; the bar is **ours** (wider than the
  published uncertainty, and the value is quoted from memory).
* **Theory vs experiment.** `E = mc²` applied to the mass defect `m_p + m_n − m_d`, with the
  CODATA 2022 masses (in u, central values, used as given numbers) and `1 u = 931.49410372 MeV`,
  gives `B_d ∈ (2.224560, 2.224572)` MeV (`deuteron_within_error_bar`). **Caveat:** the CODATA
  neutron mass is itself adjusted using this binding energy, so this is a consistency check of
  the arithmetic and of the data set, not an independent test of `E = mc²`.
* **Exact algebra.**
  - `einstein_1905_energy`, `einstein_1905_kinetic`: the Doppler-shifted energies of two
    pulses `(L/2)γ(1 ± β cos φ)` add up to `γL`, so the kinetic energy of the emitter drops by
    `L(γ − 1)`.
  - `energy_momentum`: if `γ²(1 − v²/c²) = 1` then `(γmc²)² − (γmvc)² = (mc²)²`.
  - `kinetic_ge_newton`: `1/√(1 − x) − 1 ≥ x/2` for `0 ≤ x < 1`: the relativistic kinetic
    energy is never smaller than the Newtonian one.
* **Numbers.** The electron rest energy from the CODATA electron mass of `WikiPhysics.Basic`
  (an axiom with its published bar); the energy of 1 kg in kWh and of 1 g in kilotons of TNT;
  the Q value of `⁷Li + p → 2 ⁴He`; the energy and mass fraction of `4 ¹H → ⁴He`; the Sun's
  mass-loss rate; the mass defect of burning hydrogen; the mass equivalent of Earth's rotation;
  the correction term for the Parker Solar Probe; the heat that adds 1.5 pg.
* **Not checked.** The atomic masses, the solar luminosity, Earth's moment of inertia and the
  TNT equivalent are given numbers; the 1933 lithium experiment and the 2005 test are quoted
  from the literature; the binding-energy curve of the figure is not checked.
-/

namespace WikiPhysics.MassEnergyEquivalence
open WikiPhysics

noncomputable section

/-! ## Einstein's 1905 argument -/

theorem einstein_1905_energy (L γ β φ : ℝ) :
    L / 2 * γ * (1 + β * Real.cos φ) + L / 2 * γ * (1 - β * Real.cos φ) = γ * L := by ring

/-- Kinetic-energy loss: (H₀ − H₁) − (E₀ − E₁) with H₀ − H₁ = γL and E₀ − E₁ = L. -/
theorem einstein_1905_kinetic (L γ : ℝ) : γ * L - L = L * (γ - 1) := by ring

theorem energy_momentum (m c v γ : ℝ) (hc : c ≠ 0) (hγ : γ ^ 2 * (1 - v ^ 2 / c ^ 2) = 1) :
    (γ * m * c ^ 2) ^ 2 - (γ * m * v * c) ^ 2 = (m * c ^ 2) ^ 2 := by
  have h : (γ * m * c ^ 2) ^ 2 - (γ * m * v * c) ^ 2 = (m * c ^ 2) ^ 2 * (γ ^ 2 * (1 - v ^ 2 / c ^ 2)) := by
    first | (field_simp; ring) | field_simp
  rw [h, hγ, mul_one]

theorem kinetic_ge_newton (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    x / 2 ≤ 1 / Real.sqrt (1 - x) - 1 := by
  have hpos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr (by linarith)
  have hs : Real.sqrt (1 - x) ≤ 1 - x / 2 := by
    have h2 : 1 - x ≤ (1 - x / 2) ^ 2 := by nlinarith
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by linarith)] at h3
  have hm := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ x / 2 + 1)
  rw [le_sub_iff_add_le, le_div_iff₀ hpos]
  nlinarith

/-! ## Deuteron: mass defect vs measured binding energy -/

def mp : ℝ := 1.0072764665789
def mn : ℝ := 1.00866491606
def md : ℝ := 2.013553212544
/-- MeV per atomic mass unit. -/
def uMeV : ℝ := 931.49410372

axiom Bd_meas : ℝ
/-- `2.224566 ± 0.000010 MeV` (our bar). -/
axiom Bd_meas_bar : (pm 2.224566 0.000010).mem Bd_meas

theorem deuteron_bounds : 2.224560 < (mp + mn - md) * uMeV ∧ (mp + mn - md) * uMeV < 2.224572 := by
  unfold mp mn md uMeV; constructor <;> norm_num

theorem deuteron_within_error_bar : (pm 2.224566 0.000010).mem ((mp + mn - md) * uMeV) := by
  obtain ⟨a, b⟩ := deuteron_bounds
  unfold pm Bar.mem; constructor <;> linarith

/-! ## Numbers -/

/-- Electron rest energy in eV from the CODATA electron mass (axiom of `Basic`). -/
theorem electron_rest_energy : 510998.94 < m_e * c ^ 2 / e ∧ m_e * c ^ 2 / e < 510998.96 := by
  have h := m_e_bar
  have he : (0 : ℝ) < e := by unfold e; norm_num
  unfold c
  constructor
  · rw [lt_div_iff₀ he]; unfold e; nlinarith [h.1]
  · rw [div_lt_iff₀ he]; unfold e; nlinarith [h.2]

theorem one_kg_kWh : 2.496e10 < c ^ 2 / 3.6e6 ∧ c ^ 2 / 3.6e6 < 2.497e10 := by
  unfold c; constructor <;> norm_num

theorem one_gram_TNT : 21.48 < 1e-3 * c ^ 2 / 4.184e12 ∧ 1e-3 * c ^ 2 / 4.184e12 < 21.49 := by
  unfold c; constructor <;> norm_num

/-- ⁷Li + ¹H → 2 ⁴He with atomic masses (u): Q between 17.34 and 17.35 MeV. -/
theorem lithium_Q :
    (17.34 : ℝ) < (7.016003434 + 1.00782503207 - 2 * 4.00260325413) * uMeV ∧
      (7.016003434 + 1.00782503207 - 2 * 4.00260325413) * uMeV < (17.35 : ℝ) := by
  unfold uMeV; constructor <;> norm_num

/-- 4 ¹H → ⁴He: 26.73 MeV, i.e. 0.712 % of the mass. -/
theorem fusion_pp :
    (26.73 : ℝ) < (4 * 1.00782503207 - 4.00260325413) * uMeV ∧
      (4 * 1.00782503207 - 4.00260325413) * uMeV < (26.74 : ℝ) ∧
      (0.00711 : ℝ) < (4 * 1.00782503207 - 4.00260325413) / (4 * 1.00782503207) ∧
      (4 * 1.00782503207 - 4.00260325413) / (4 * 1.00782503207) < (0.00712 : ℝ) := by
  unfold uMeV; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Solar mass loss L☉/c² for L☉ = 3.828 × 10²⁶ W: about 4.26 × 10⁹ kg/s. -/
theorem sun_mass_loss : 4.25e9 < 3.828e26 / c ^ 2 ∧ 3.828e26 / c ^ 2 < 4.27e9 := by
  unfold c; constructor <;> norm_num

/-- Burning hydrogen, 286 kJ per mole of water: 3.18 × 10⁻¹² kg, a fraction 1.77 × 10⁻¹⁰ of 18.015 g. -/
theorem chemical_defect :
    3.18e-12 < 286e3 / c ^ 2 ∧ 286e3 / c ^ 2 < 3.19e-12 ∧
      1.76e-10 < 286e3 / c ^ 2 / 18.015e-3 ∧ 286e3 / c ^ 2 / 18.015e-3 < 1.78e-10 := by
  unfold c; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Earth's rotation, I = 8.04 × 10³⁷ kg m², ω = 7.2921 × 10⁻⁵ rad/s. -/
theorem earth_rotation :
    (2.13e29 : ℝ) < 1 / 2 * 8.04e37 * (7.2921e-5) ^ 2 ∧ (1 / 2 * 8.04e37 * (7.2921e-5) ^ 2 : ℝ) < 2.14e29 ∧
      2.37e12 < 1 / 2 * 8.04e37 * (7.2921e-5) ^ 2 / c ^ 2 ∧
      1 / 2 * 8.04e37 * (7.2921e-5) ^ 2 / c ^ 2 < 2.39e12 := by
  unfold c; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Relative size of the first correction (3/4)(v/c)² at v = 68 600 m/s. -/
theorem parker_correction : 3.9e-8 < 3 / 4 * (68600 / c) ^ 2 ∧ 3 / 4 * (68600 / c) ^ 2 < 4.0e-8 := by
  unfold c; constructor <;> norm_num

/-- 1.5 pg corresponds to about 135 J. -/
theorem kilogram_heat : 134 < 1.5e-15 * c ^ 2 ∧ 1.5e-15 * c ^ 2 < 135 := by
  unfold c; constructor <;> norm_num

end

end WikiPhysics.MassEnergyEquivalence
