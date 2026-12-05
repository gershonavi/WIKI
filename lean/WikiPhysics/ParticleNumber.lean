import WikiPhysics.Basic

/-!
# Particle number (מספר חלקיקים)

* Counting by weighing: 18.015 g of water is 1 mol, N = N_A = 6.02214076·10²³ (exact since 2019).
* Loschmidt: n = P/(kT) at 101 325 Pa and 273.15 K lies in (2.686, 2.687)·10²⁵ m⁻³.
* Ideal-gas fluctuations: ΔN/N = 1/√N; for N = 2.5·10⁷ (about 1 µm³ of air) it is 2·10⁻⁴.
* Helium at room conditions: nλ³ = 3.2·10⁻⁶ ≪ 1 (classical), so μ = kT ln(nλ³) < 0.
* Laser shot noise: 1 mW at 633 nm carries P λ/(hc) ∈ (3.18, 3.19)·10¹⁵ photons per second.
* Particle number vs mass: one 20 nm particle (ρ = 1 g/cm³) weighs ρπd³/6; 1 µg/m³ of them is
  between 2.38·10⁵ and 2.39·10⁵ per cm³; for 2.5 µm particles the ratio is (2.5 µm / 20 nm)³ = 1 953 125.
* Counting atoms in silicon (X-ray crystal density): N_A = 8M/(ρa³) with M = 28.0855 g/mol, ρ = 2329.0 kg/m³,
  a = 543.1020511 pm is within 10⁻⁴ of the IAC 2017 measurement 6.022140526(70)·10²³; four or two atoms per
  cell (fcc, bcc) are excluded.
-/

namespace WikiPhysics.ParticleNumber

theorem loschmidt : (2.686e25 : ℝ) < 101325 / (1.380649e-23 * 273.15) ∧
    101325 / (1.380649e-23 * 273.15) < (2.687e25 : ℝ) := by norm_num

theorem fluctuation_um3 : (1 : ℝ) / Real.sqrt 2.5e7 = 2e-4 := by
  rw [show (2.5e7 : ℝ) = 5000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

theorem classical_helium (x : ℝ) (hx : x = 3.2e-6) : x < 1 := by rw [hx]; norm_num

theorem laser_photons : (3.18e15 : ℝ) < 1e-3 * 633e-9 / (6.62607015e-34 * 299792458) ∧
    1e-3 * 633e-9 / (6.62607015e-34 * 299792458) < (3.19e15 : ℝ) := by norm_num

theorem ultrafine_count : 2.38e5 < 1e-9 / (1000 * Real.pi * (20e-9) ^ 3 / 6) / 1e6 ∧
    1e-9 / (1000 * Real.pi * (20e-9) ^ 3 / 6) / 1e6 < 2.39e5 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < 1000 * Real.pi * (20e-9) ^ 3 / 6 := by positivity
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hp]; nlinarith

theorem size_ratio_cubed : ((2.5e-6 : ℝ) / 20e-9) ^ 3 = 1953125 := by norm_num

noncomputable def NA_xrcd (atoms : ℝ) : ℝ := atoms * 0.0280855 / (2329.0 * (5.431020511e-10) ^ 3)

axiom NA_IAC : ℝ
axiom NA_IAC_bar : (pm 6.022140526e23 0.000000070e23).mem NA_IAC

theorem diamond_cell_within (N : ℝ) (hN : (pm 6.022140526e23 0.000000070e23).mem N) :
    |NA_xrcd 8 - N| < 1e-4 * N := by
  obtain ⟨h1, h2⟩ := hN
  norm_num at h1 h2
  unfold NA_xrcd
  rw [abs_lt]; constructor <;> norm_num <;> linarith

theorem fcc_excluded (N : ℝ) (hN : (pm 6.022140526e23 0.000000070e23).mem N) :
    ¬ (|NA_xrcd 4 - N| < 1e-4 * N) := by
  obtain ⟨h1, h2⟩ := hN
  norm_num at h1 h2
  unfold NA_xrcd
  rw [abs_lt]; rintro ⟨h, _⟩; norm_num at h; linarith

theorem bcc_excluded (N : ℝ) (hN : (pm 6.022140526e23 0.000000070e23).mem N) :
    ¬ (|NA_xrcd 2 - N| < 1e-4 * N) := by
  obtain ⟨h1, h2⟩ := hN
  norm_num at h1 h2
  unfold NA_xrcd
  rw [abs_lt]; rintro ⟨h, _⟩; norm_num at h; linarith

end WikiPhysics.ParticleNumber
