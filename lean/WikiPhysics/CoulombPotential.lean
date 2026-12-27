import Mathlib

/-!
# Coulomb potential (פוטנציאל קולון)

What is checked:
* `hartree_eV`: `k_e e / a₀` lies between 27.21 V and 27.22 V (CODATA constants as inputs;
  `e` is exact in SI).
* `radial_laplacian_flux`: for `f = 1/r`, `r² f'(r) = r² · (−1/r²) = −1` is constant, so the
  radial Laplacian vanishes away from the origin.
* `gauss_flux`: the flux `q/ε₀` for `q = 1 nC` lies between 112.9 and 113.0 V·m, and
  `field_times_area`: `k_e q / R² · 4πR² = 4π k_e q` for every `R > 0`.
* `fourier_yukawa`: `(4π/k)·(k/(k²+μ²)) = 4π/(k²+μ²)`.
* `circular_energy`: `κ/(2r) − κ/r = −κ/(2r)` (virial theorem for a circular orbit).
* `bohr_radius`: with `r = n²ħ²/(mκ)` the circular-orbit condition `m v² = κ/r`,
  `v = nħ/(mr)`, holds.
* `degeneracy`: `∑_{ℓ<n} (2ℓ+1) = n²`.
* `lyman_theory`: the reduced-mass Bohr formula `4(1+mₑ/mₚ)/(3R∞)` lies between
  121.568 nm and 121.569 nm.
* `lyman_within_error_bar`: it agrees with the measured line to better than 0.01 nm.
* `closest_approach`, `rutherford_90`: 5 MeV alpha on gold, `d` between 45.4 and 45.6 fm and
  `dσ/dΩ(90°)` between 517 and 519 fm²/sr.
* `debye_length`: `λ_D` for `n = 1e18 m⁻³`, `kT = 2 eV` lies between 10 μm and 11 μm.
* `uniform_sphere_match`: the interior potential `(3 − r²/R²)/(2R)` equals `1/R` at `r = R`.

**Experimental axiom (our bar).** `lyman_alpha_measured`: the vacuum wavelength of hydrogen
Lyman-alpha lies between 121.562 nm and 121.572 nm. The line is near 121.567 nm (its two
fine-structure components differ by about 0.0005 nm); the ±0.005 nm bar is ours, chosen wide,
and is not a published uncertainty. CODATA values of R∞, mₚ/mₑ, a₀ and ε₀ are used as inputs.

Not checked: the divergence-theorem/delta-function argument, the Fourier integral itself, the
Kepler orbit shapes, the Schrödinger solution and the figure.
-/

namespace WikiPhysics.CoulombPotential

noncomputable section

/-- Coulomb constant `1/(4π ε₀)` in N m² C⁻² (CODATA 2018 input). -/
def kC : ℝ := 8.9875517923e9
/-- Elementary charge (exact SI). -/
def eC : ℝ := 1.602176634e-19
/-- Bohr radius in m (CODATA input). -/
def a0 : ℝ := 5.29177210903e-11
/-- Vacuum permittivity in F/m (CODATA input). -/
def eps0 : ℝ := 8.8541878128e-12

theorem hartree_eV : (27.21 : ℝ) < kC * eC / a0 ∧ kC * eC / a0 < (27.22 : ℝ) := by
  unfold kC eC a0
  constructor <;> norm_num

theorem radial_laplacian_flux (r : ℝ) (hr : r ≠ 0) : r ^ 2 * (-1 / r ^ 2) = -1 := by
  first | (field_simp; ring) | field_simp

theorem field_times_area (k q R : ℝ) (hR : 0 < R) :
    k * q / R ^ 2 * (4 * Real.pi * R ^ 2) = 4 * Real.pi * k * q := by
  have : R ≠ 0 := ne_of_gt hR
  first | (field_simp; ring) | field_simp

theorem gauss_flux : (112.9 : ℝ) < 1e-9 / eps0 ∧ 1e-9 / eps0 < (113.0 : ℝ) := by
  unfold eps0
  constructor <;> norm_num

theorem fourier_yukawa (k μ : ℝ) (hk : k ≠ 0) (hkm : k ^ 2 + μ ^ 2 ≠ 0) :
    4 * Real.pi / k * (k / (k ^ 2 + μ ^ 2)) = 4 * Real.pi / (k ^ 2 + μ ^ 2) := by
  first | (field_simp; ring) | field_simp

theorem circular_energy (κ r : ℝ) (hr : r ≠ 0) : κ / (2 * r) - κ / r = -(κ / (2 * r)) := by
  first | (field_simp; ring) | field_simp

theorem bohr_radius (m κ ħ n : ℝ) (hm : m ≠ 0) (hκ : κ ≠ 0) (hh : ħ ≠ 0) (hn : n ≠ 0) :
    m * (n * ħ / (m * (n ^ 2 * ħ ^ 2 / (m * κ)))) ^ 2 = κ / (n ^ 2 * ħ ^ 2 / (m * κ)) := by
  first | (field_simp; ring) | field_simp

theorem degeneracy (n : ℕ) : ∑ l ∈ Finset.range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Reduced-mass Bohr prediction for Lyman-alpha, in metres. -/
def lymanTheory : ℝ := 4 * (1 + 1 / 1836.15267343) / (3 * 10973731.568160)

theorem lyman_theory : (121.568e-9 : ℝ) < lymanTheory ∧ lymanTheory < (121.569e-9 : ℝ) := by
  unfold lymanTheory
  constructor <;> norm_num

/-- Measured vacuum wavelength of H Lyman-alpha (m); our bar. -/
axiom lymanMeasured : ℝ
axiom lyman_alpha_measured :
  (121.562e-9 : ℝ) < lymanMeasured ∧ lymanMeasured < (121.572e-9 : ℝ)

theorem lyman_within_error_bar : |lymanTheory - lymanMeasured| < (1e-11 : ℝ) := by
  obtain ⟨h1, h2⟩ := lyman_theory
  obtain ⟨h3, h4⟩ := lyman_alpha_measured
  rw [abs_lt]
  constructor <;> linarith

theorem closest_approach :
    (45.4 : ℝ) < 2 * 79 * 1.43996448 / 5 ∧ 2 * 79 * 1.43996448 / 5 < (45.6 : ℝ) := by
  constructor <;> norm_num

/-- `(d/4)² / sin⁴ 45° = (d/4)² · 4`. -/
theorem rutherford_90 :
    (517 : ℝ) < (2 * 79 * 1.43996448 / 5 / 4) ^ 2 * 4 ∧
      (2 * 79 * 1.43996448 / 5 / 4) ^ 2 * 4 < (519 : ℝ) := by
  constructor <;> norm_num

/-- `λ_D² = ε₀ (kT/e) / (n e)` with `kT/e = 2 V`, `n = 1e18`. -/
theorem debye_length :
    (1.0e-5 : ℝ) ^ 2 < eps0 * 2 / (1e18 * eC) ∧ eps0 * 2 / (1e18 * eC) < (1.1e-5 : ℝ) ^ 2 := by
  unfold eps0 eC
  constructor <;> norm_num

theorem uniform_sphere_match (R : ℝ) (hR : R ≠ 0) : (3 - R ^ 2 / R ^ 2) / (2 * R) = 1 / R := by
  have h : R ^ 2 / R ^ 2 = 1 := by
    have : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
    exact div_self this
  rw [h]
  first | (field_simp; ring) | field_simp | ring

theorem lyman_energy : (13.606 : ℝ) * (1 - 1 / 4) = 10.2045 := by norm_num

end

end WikiPhysics.CoulombPotential
