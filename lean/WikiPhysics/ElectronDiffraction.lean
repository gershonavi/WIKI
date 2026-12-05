import WikiPhysics.Basic

/-!
# Electron diffraction

Checks for the Hebrew article "עקיפת אלקטרונים":

* the relativistic dispersion `(pc)² = E(2m₀c² + E)` written as `E = h²k²/(2m*)` needs
  `m* = m₀ + E/(2c²)`;
* the wavelength of 200 keV electrons is 2.51 pm, and of 54 eV electrons 0.167 nm
  (with `m₀c²` as a measured axiom and `hc` exact);
* Davisson–Germer: `d sin φ` with `d = 0.215` nm and `φ = 50°` (bounds on `sin 50°`) agrees with
  the de Broglie wavelength to about 1.5%;
* the fcc structure factor `1 + (-1)^(h+k) + (-1)^(h+l) + (-1)^(k+l)` is 4 for unmixed and 0 for
  mixed indices;
* the scattering variable `s = (4π/λ) sin(θ/2)` equals `2π/d` at the Bragg condition;
* the Bragg angle at 200 keV for Au(200) is about 6 mrad.
-/

namespace WikiPhysics.ElectronDiffraction

open WikiPhysics

/-- `E = h²k²/(2m*)` with `h²k² = E(2m₀c² + E)/c²` forces `m* = m₀ + E/(2c²)`. -/
theorem effective_mass (E m0 c0 : ℝ) (hE : E ≠ 0) (hc : c0 ≠ 0) :
    (E * (2 * m0 * c0 ^ 2 + E) / c0 ^ 2) / (2 * E) = m0 + E / (2 * c0 ^ 2) := by
  field_simp <;> ring

/-- `hc` in eV·nm, from the exact SI values of `h`, `c` and `e`. -/
theorem hc_eVnm : h * c / e * 1e9 = 6.62607015e-34 * 299792458 / 1.602176634e-19 * 1e9 := by
  unfold h c e; ring

theorem hc_bounds : (1239.8419 : ℝ) < 6.62607015e-34 * 299792458 / 1.602176634e-19 * 1e9 ∧
    6.62607015e-34 * 299792458 / 1.602176634e-19 * 1e9 < (1239.8420 : ℝ) := by
  constructor <;> norm_num

/-- Electron rest energy in eV (CODATA 2018). -/
axiom mec2 : ℝ
axiom mec2_bar : (pm 510998.95 0.00015).mem mec2

/-- 200 keV: `λ = hc/√(E(2m₀c²+E))` is between 2.50 and 2.51 pm (here in nm). -/
theorem lambda_200keV :
    (2.50e-3 : ℝ) < 1239.8420 / Real.sqrt (2e5 * (2 * mec2 + 2e5)) ∧
      1239.8419 / Real.sqrt (2e5 * (2 * mec2 + 2e5)) < (2.51e-3 : ℝ) := by
  obtain ⟨h1, h2⟩ := mec2_bar
  simp only [pm] at h1 h2
  have hin : 0 < 2e5 * (2 * mec2 + 2e5) := by nlinarith
  have hs := Real.sqrt_pos.mpr hin
  have sq := Real.sq_sqrt hin.le
  have up : Real.sqrt (2e5 * (2 * mec2 + 2e5)) < 494400 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have lo : (494000 : ℝ) < Real.sqrt (2e5 * (2 * mec2 + 2e5)) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-- 54 eV (non-relativistic): `λ = hc/√(2 m₀c² E)` between 0.1668 and 0.1670 nm. -/
theorem lambda_54eV :
    (0.1668 : ℝ) < 1239.8419 / Real.sqrt (2 * mec2 * 54) ∧
      1239.8420 / Real.sqrt (2 * mec2 * 54) < (0.1670 : ℝ) := by
  obtain ⟨h1, h2⟩ := mec2_bar
  simp only [pm] at h1 h2
  have hin : 0 < 2 * mec2 * 54 := by nlinarith
  have hs := Real.sqrt_pos.mpr hin
  have up : Real.sqrt (2 * mec2 * 54) < 7429 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have lo : (7428 : ℝ) < Real.sqrt (2 * mec2 * 54) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-- Davisson–Germer: with `sin 50° = 0.766` (`0.765 ≤ sin φ ≤ 0.767`) the grating relation gives
`0.1644 ≤ d sin φ ≤ 0.1650` nm, within 1.5% of the 0.1669 nm de Broglie wavelength. -/
theorem davisson_germer (s : ℝ) (h1 : 0.765 ≤ s) (h2 : s ≤ 0.767) :
    0.1644 ≤ 0.215 * s ∧ 0.215 * s ≤ 0.1650 ∧ |0.215 * s - 0.1669| < 0.015 * 0.1669 := by
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_lt]; constructor <;> linarith

/-- fcc structure factor (in units of the atomic form factor). -/
def Ffcc (h k l : ℕ) : ℤ := 1 + (-1) ^ (h + k) + (-1) ^ (h + l) + (-1) ^ (k + l)

theorem fcc_rules : Ffcc 1 1 1 = 4 ∧ Ffcc 2 0 0 = 4 ∧ Ffcc 2 2 0 = 4 ∧ Ffcc 3 1 1 = 4 ∧
    Ffcc 1 0 0 = 0 ∧ Ffcc 1 1 0 = 0 ∧ Ffcc 2 1 0 = 0 := by
  unfold Ffcc; norm_num

/-- At the Bragg condition `2 d sin(θ/2) = λ`, the gas-diffraction variable
`s = (4π/λ) sin(θ/2)` equals `2π/d`. -/
theorem scattering_variable (lam d x : ℝ) (hd : d ≠ 0) (hl : lam ≠ 0) (bragg : 2 * d * x = lam) :
    4 * Real.pi / lam * x = 2 * Real.pi / d := by
  subst bragg
  have hx : x ≠ 0 := by intro h0; apply hl; rw [h0]; ring
  field_simp <;> ring

/-- Au(200): `d = a/2 = 0.2039` nm; `θ_B ≈ λ/(2d)` at 200 keV is between 6.1 and 6.2 mrad. -/
theorem bragg_angle_gold : (6.1e-3 : ℝ) < 2.508e-3 / (2 * 0.2039) ∧
    (2.508e-3 : ℝ) / (2 * 0.2039) < 6.2e-3 := by
  constructor <;> norm_num

end WikiPhysics.ElectronDiffraction
