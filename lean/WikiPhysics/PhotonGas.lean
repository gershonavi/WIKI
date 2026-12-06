import WikiPhysics.Basic

/-!
# Photon gas (גז פוטונים)

* Stefan–Boltzmann constant from Planck's law: σ = 2π⁵k⁴/(15h³c²) with the exact SI constants;
  using 3.141592 < π < 3.141593 it lies between 5.67035·10⁻⁸ and 5.67041·10⁻⁸ W m⁻² K⁻⁴.
* Measured (Quinn & Martin, NPL 1985, total-radiation radiometry): σ = (5.66967 ± 0.00076)·10⁻⁸.
  Bose–Einstein statistics (∫x³/(eˣ−1) = π⁴/15) is inside; Maxwell–Boltzmann statistics
  (∫x³e⁻ˣ = 6) and Fermi–Dirac statistics (7/8 of the Bose value) are excluded.
* PV/(NkT) = ζ(4)/ζ(3) ∈ (0.900, 0.901); energy per photon π⁴/(30ζ(3)) kT ∈ (2.70, 2.71) kT;
  entropy per photon 2π⁴/(45ζ(3)) k ∈ (3.60, 3.61) k (ζ(3) = 1.2020569 to 8 digits).
* CMB at 2.72548 K: n = 16πζ(3)(kT/hc)³ between 410 and 412 photons per cm³.
* Radiation pressure (4σ/3c)T⁴ at the Sun's centre (1.57·10⁷ K): between 1.5·10¹³ and 1.55·10¹³ Pa;
  in a 500 K oven: between 1.57·10⁻⁵ and 1.58·10⁻⁵ Pa.
* Photon BEC in a dye microcavity: N_c = (π²/3)(kT/ħΩ)² at 300 K, Ω = 2π·41 GHz, between 76 000 and 77 000.
-/

namespace WikiPhysics.PhotonGas

open Real

theorem pi_pow5_bounds : (306.0193 : ℝ) < π ^ 5 ∧ π ^ 5 < 306.0199 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp : (0 : ℝ) ≤ 3.141592 := by norm_num
  constructor
  · have := pow_lt_pow_left₀ h1 hp (by norm_num : (5 : ℕ) ≠ 0)
    have h5 : (306.0193 : ℝ) < 3.141592 ^ 5 := by norm_num
    linarith
  · have := pow_lt_pow_left₀ h2 (by linarith) (by norm_num : (5 : ℕ) ≠ 0)
    have h5 : (3.141593 : ℝ) ^ 5 < 306.0199 := by norm_num
    linarith

/-- σ / π⁵ = 2k⁴/(15h³c²), a plain number. -/
noncomputable def sigmaCoeff : ℝ := 2 * kB ^ 4 / (15 * h ^ 3 * c ^ 2)

theorem sigmaCoeff_bounds : (1.85294e-10 : ℝ) < sigmaCoeff ∧ sigmaCoeff < 1.85295e-10 := by
  unfold sigmaCoeff kB h c; constructor <;> norm_num

/-- Stefan–Boltzmann constant from Bose–Einstein statistics. -/
noncomputable def sigmaBE : ℝ := π ^ 5 * sigmaCoeff

theorem sigmaBE_bounds : (5.67035e-8 : ℝ) < sigmaBE ∧ sigmaBE < 5.67041e-8 := by
  obtain ⟨p1, p2⟩ := pi_pow5_bounds
  obtain ⟨s1, s2⟩ := sigmaCoeff_bounds
  unfold sigmaBE
  constructor
  · have := mul_lt_mul'' p1 s1 (by norm_num) (by norm_num)
    have e : (5.67035e-8 : ℝ) < 306.0193 * 1.85294e-10 := by norm_num
    linarith
  · have := mul_lt_mul'' p2 s2 (by positivity) (by linarith)
    have e : (306.0199 : ℝ) * 1.85295e-10 < 5.67041e-8 := by norm_num
    linarith

axiom sigmaMeasured : ℝ
axiom sigmaMeasured_bar : (pm 5.66967e-8 0.00076e-8).mem sigmaMeasured

theorem bose_within_error_bar : (pm 5.66967e-8 0.00076e-8).mem sigmaBE := by
  obtain ⟨h1, h2⟩ := sigmaBE_bounds
  constructor
  · show (5.66967e-8 : ℝ) - 0.00076e-8 ≤ sigmaBE; linarith
  · show sigmaBE ≤ (5.66967e-8 : ℝ) + 0.00076e-8; linarith

/-- Classical (Maxwell–Boltzmann) photons: ∫x³e⁻ˣ dx = 6 instead of π⁴/15, so σ_MB = σ·90/π⁴ = 6·15·π·σCoeff. -/
noncomputable def sigmaMB : ℝ := 90 * π * sigmaCoeff

theorem boltzmann_excluded : ¬ (pm 5.66967e-8 0.00076e-8).mem sigmaMB := by
  rintro ⟨h1, _⟩
  have h1' : (5.66967e-8 : ℝ) - 0.00076e-8 ≤ sigmaMB := h1
  have hp2 := Real.pi_lt_d6
  have hp1 := Real.pi_gt_d6
  obtain ⟨_, s2⟩ := sigmaCoeff_bounds
  have m := mul_lt_mul'' hp2 s2 (by linarith) (by unfold sigmaCoeff kB h c; norm_num)
  have e : (3.141593 : ℝ) * 1.85295e-10 * 90 < 5.3e-8 := by norm_num
  unfold sigmaMB at h1'
  nlinarith

/-- Fermions: 7/8 of the Bose value. -/
theorem fermi_excluded : ¬ (pm 5.66967e-8 0.00076e-8).mem (7 / 8 * sigmaBE) := by
  rintro ⟨h1, _⟩
  have h1' : (5.66967e-8 : ℝ) - 0.00076e-8 ≤ 7 / 8 * sigmaBE := h1
  have := sigmaBE_bounds.2
  linarith

/-! ## Equation of state and per-photon averages (ζ(3) = 1.2020569) -/

theorem pi_pow4_bounds : (97.40900 : ℝ) < π ^ 4 ∧ π ^ 4 < 97.40914 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor
  · have := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
    have h5 : (97.40900 : ℝ) < 3.141592 ^ 4 := by norm_num
    linarith
  · have := pow_lt_pow_left₀ h2 (by linarith) (by norm_num : (4 : ℕ) ≠ 0)
    have h5 : (3.141593 : ℝ) ^ 4 < 97.40914 := by norm_num
    linarith

theorem pv_over_nkt : (0.900 : ℝ) < π ^ 4 / 90 / 1.2020569 ∧ π ^ 4 / 90 / 1.2020569 < 0.901 := by
  obtain ⟨a, b⟩ := pi_pow4_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]; linarith

theorem energy_per_photon : (2.70 : ℝ) < π ^ 4 / 15 / (2 * 1.2020569) ∧ π ^ 4 / 15 / (2 * 1.2020569) < 2.71 := by
  obtain ⟨a, b⟩ := pi_pow4_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]; linarith

theorem entropy_per_photon : (3.60 : ℝ) < 4 * π ^ 4 / (90 * 1.2020569) ∧ 4 * π ^ 4 / (90 * 1.2020569) < 3.61 := by
  obtain ⟨a, b⟩ := pi_pow4_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-! ## Worked examples -/

/-- CMB photon density, per m³. -/
theorem cmb_density : (410e6 : ℝ) < 16 * π * 1.2020569 * (kB * 2.72548 / (h * c)) ^ 3 ∧
    16 * π * 1.2020569 * (kB * 2.72548 / (h * c)) ^ 3 < 412e6 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have e1 : (189.4 : ℝ) < kB * 2.72548 / (h * c) := by unfold kB h c; norm_num
  have e2 : kB * 2.72548 / (h * c) < (189.5 : ℝ) := by unfold kB h c; norm_num
  have q1 : (189.4 : ℝ) ^ 3 < (kB * 2.72548 / (h * c)) ^ 3 := pow_lt_pow_left₀ e1 (by norm_num) (by norm_num)
  have q2 : (kB * 2.72548 / (h * c)) ^ 3 < (189.5 : ℝ) ^ 3 := pow_lt_pow_left₀ e2 (by linarith) (by norm_num)
  have m1 := mul_lt_mul'' h1 q1 (by norm_num) (by norm_num)
  have m2 := mul_lt_mul'' h2 q2 (by linarith) (by positivity)
  have c1 : (410e6 : ℝ) < 16 * 1.2020569 * (3.141592 * 189.4 ^ 3) := by norm_num
  have c2 : 16 * 1.2020569 * ((3.141593 : ℝ) * 189.5 ^ 3) < 412e6 := by norm_num
  constructor <;> nlinarith

theorem sun_core_pressure : (1.5e13 : ℝ) < 4 * 5.670374e-8 / (3 * 299792458) * (1.57e7) ^ 4 ∧
    4 * 5.670374e-8 / (3 * 299792458) * (1.57e7 : ℝ) ^ 4 < 1.55e13 := by norm_num

theorem oven_pressure : (1.57e-5 : ℝ) < 4 * 5.670374e-8 / (3 * 299792458) * 500 ^ 4 ∧
    4 * 5.670374e-8 / (3 * 299792458) * (500 : ℝ) ^ 4 < 1.58e-5 := by norm_num

/-- Critical photon number in a 2D harmonic trap, Klaers et al. conditions. -/
theorem photon_bec_critical : (76000 : ℝ) < π ^ 2 / 3 * (kB * 300 / (h * 4.1e10)) ^ 2 ∧
    π ^ 2 / 3 * (kB * 300 / (h * 4.1e10)) ^ 2 < 77000 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have r : (kB * 300 / (h * 4.1e10)) ^ 2 = ((1.380649e-23 : ℝ) * 300 / (6.62607015e-34 * 4.1e10)) ^ 2 := by
    simp only [kB, h]
  have b1 : (23244 : ℝ) < ((1.380649e-23 : ℝ) * 300 / (6.62607015e-34 * 4.1e10)) ^ 2 := by norm_num
  have b2 : ((1.380649e-23 : ℝ) * 300 / (6.62607015e-34 * 4.1e10)) ^ 2 < 23246 := by norm_num
  have sq1 : (3.141592 : ℝ) ^ 2 < π ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have sq2 : π ^ 2 < (3.141593 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 (by linarith) (by norm_num)
  have m1 := mul_lt_mul'' sq1 b1 (by norm_num) (by norm_num)
  have m2 := mul_lt_mul'' sq2 b2 (by positivity) (by positivity)
  have c1 : (76000 : ℝ) < (3.141592 ^ 2 * 23244) / 3 := by norm_num
  have c2 : ((3.141593 : ℝ) ^ 2 * 23246) / 3 < 77000 := by norm_num
  rw [r]
  constructor <;> nlinarith

/-- Isothermal creation: Q = U − W = U + U/3 = 4U/3 = H. -/
theorem heat_is_enthalpy (U : ℝ) : U - (-(U / 3)) = 4 / 3 * U := by ring

end WikiPhysics.PhotonGas
