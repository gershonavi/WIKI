import WikiPhysics.Basic

/-!
# Scintillation — worked numbers

* Compton scattering: Δλ = (h/mc)(1 − cos θ), Compton edge T_max = 2E²/(mc² + 2E) and the
  back-scatter peak for ¹³⁷Cs (661.657 keV);
* pair-production threshold 2mc²;
* light yield of NaI(Tl): photons per event, electron–hole pairs E/(βE_g), and the product S·Q;
* the statistical limit of energy resolution 2.355/√N_pe;
* Platt's perimeter free-electron model: E_q = q²h²/(2ml²) (with h, not ħ);
* Compton's 1923 measurement of the shift at 90°.
-/

namespace WikiPhysics.Scintillation

/-- Compton wavelength h/(m_e c) in ångström ∈ (0.024263, 0.024264). -/
theorem compton_wavelength :
    (0.024263 : ℝ) < 6.62607015e-34 / (9.1093837e-31 * 299792458) * 1e10 ∧
    6.62607015e-34 / (9.1093837e-31 * 299792458) * 1e10 < (0.024264 : ℝ) := by
  constructor <;> norm_num

/-- Compton edge: maximum electron energy for E = 661.657 keV, mc² = 510.99895 keV:
2E²/(mc² + 2E) ∈ (477.3, 477.4) keV. -/
theorem compton_edge : (477.3 : ℝ) < 2 * 661.657 ^ 2 / (510.99895 + 2 * 661.657) ∧
    2 * 661.657 ^ 2 / (510.99895 + 2 * 661.657) < (477.4 : ℝ) := by
  constructor <;> norm_num

/-- The Compton edge formula from E' = E/(1 + 2E/mc²) at θ = 180°: E − E' = 2E²/(mc² + 2E). -/
theorem edge_formula (E mc : ℝ) (h : mc + 2 * E ≠ 0) (hm : mc ≠ 0) :
    E - E / (1 + 2 * E / mc) = 2 * E ^ 2 / (mc + 2 * E) := by
  have h1 : 1 + 2 * E / mc = (mc + 2 * E) / mc := by field_simp
  rw [h1, div_div_eq_mul_div, eq_div_iff h, sub_mul, div_mul_cancel₀ (E * mc) h]; ring

/-- Back-scatter peak: E' = 661.657 − 477.334 ∈ (184.3, 184.4) keV. -/
theorem backscatter : (184.3 : ℝ) < 661.657 - 2 * 661.657 ^ 2 / (510.99895 + 2 * 661.657) ∧
    661.657 - 2 * 661.657 ^ 2 / (510.99895 + 2 * 661.657) < (184.4 : ℝ) := by
  constructor <;> norm_num

/-- Pair-production threshold 2mc² = 1021.9979 keV. -/
theorem pair_threshold : 2 * (510.99895 : ℝ) = 1021.9979 := by norm_num

/-- NaI(Tl): 38 photons/keV × 662 keV = 25 156 photons; electron–hole pairs 662000/(2.5·5.9)
≈ 44 881; S·Q = 25156/44881 ∈ (0.56, 0.561). -/
theorem light_yield : (38 : ℝ) * 662 = 25156 ∧
    (0.56 : ℝ) < 25156 / (662000 / (2.5 * 5.9)) ∧ 25156 / (662000 / (2.5 * 5.9)) < (0.561 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Poisson limit of resolution with 25% photocathode efficiency: N_pe = 6289 photoelectrons,
FWHM = 2.355/√N ∈ (2.96 %, 2.98 %), checked on the squares. -/
theorem resolution_limit : (0.0296 : ℝ) ^ 2 < 2.355 ^ 2 / 6289 ∧ (2.355 : ℝ) ^ 2 / 6289 < 0.0298 ^ 2 := by
  constructor <;> norm_num

/-- Perimeter model: ψ ∝ cos(2πqx/l) has k = 2πq/l, so E = ħ²k²/2m = q²h²/(2ml²) when ħ = h/2π. -/
theorem platt_energy (h m l q : ℝ) (hm : m ≠ 0) (hl : l ≠ 0) (hπ : Real.pi ≠ 0) :
    (h / (2 * Real.pi)) ^ 2 * (2 * Real.pi * q / l) ^ 2 / (2 * m) = q ^ 2 * h ^ 2 / (2 * m * l ^ 2) := by
  field_simp

/-- Benzene in the perimeter model: l = 6 × 1.39 Å, HOMO q = 1 → LUMO q = 2, ΔE = 3h²/(2ml²)
∈ (6.48, 6.50) eV. -/
theorem benzene_gap :
    (6.48 : ℝ) < 3 * 6.62607015e-34 ^ 2 / (2 * 9.1093837e-31 * (6 * 1.39e-10) ^ 2) / 1.602176634e-19 ∧
    3 * 6.62607015e-34 ^ 2 / (2 * 9.1093837e-31 * (6 * 1.39e-10) ^ 2) / 1.602176634e-19 < (6.50 : ℝ) := by
  constructor <;> norm_num

/-- Compton (1923): shift at 90° = 0.024 Å within 3 %, i.e. 0.024 ± 0.00072 Å. -/
axiom dLambda90 : ℝ
axiom dLambda90_measured : (pm 0.024 0.00072).mem dLambda90

/-- Δλ(90°) = h/mc · (1 − cos 90°) = h/mc lies inside the error bar. -/
theorem compton_within_error_bar :
    (pm 0.024 0.00072).mem (6.62607015e-34 / (9.1093837e-31 * 299792458) * 1e10 * (1 - 0)) := by
  constructor <;> norm_num

/-- Classical Thomson scattering (no shift) is excluded. -/
theorem thomson_excluded : ¬ (pm 0.024 0.00072).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Scattering off a whole carbon atom (mass 12 × 1822.888 m_e) would shift by only ~1.1e-6 Å:
excluded. -/
theorem atom_recoil_excluded :
    ¬ (pm 0.024 0.00072).mem (6.62607015e-34 / (9.1093837e-31 * 12 * 1822.888 * 299792458) * 1e10) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.Scintillation
