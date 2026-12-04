import WikiPhysics.Basic

/-!
# יחידות אטומיות (Atomic units)

* The Bohr model gives `a₀ = κ ħ² / (m e²)` and `E_h = e²/(κ a₀) = ħ²/(m a₀²)` (with
  `κ = 4π ε₀`): the two expressions for the hartree agree.
* `a₀ = ħ/(α m c)`, `E_h = α² m c²`, velocity unit `α c`.
* Hydrogen's ionisation energy from the hartree with the reduced-mass correction agrees with the
  measured value to about 10⁻⁵ (the rest is relativity and QED).
-/

namespace WikiPhysics.AtomicUnits
open WikiPhysics

/-- With `a₀ = κ ħ²/(m e²)`, the kinetic scale `ħ²/(m a₀²)` equals the Coulomb scale `e²/(κ a₀)`. -/
theorem hartree_two_forms (κ ħ m e : ℝ) (hκ : κ ≠ 0) (hħ : ħ ≠ 0) (hm : m ≠ 0) (he : e ≠ 0) :
    ħ ^ 2 / (m * (κ * ħ ^ 2 / (m * e ^ 2)) ^ 2) = e ^ 2 / (κ * (κ * ħ ^ 2 / (m * e ^ 2))) := by
  field_simp <;> ring

/-- `a₀ = ħ/(α m c)` with `α = e²/(κ ħ c)`. -/
theorem bohr_radius_alpha (κ ħ m e c : ℝ) (hκ : κ ≠ 0) (hħ : ħ ≠ 0) (hm : m ≠ 0) (he : e ≠ 0)
    (hc : c ≠ 0) : κ * ħ ^ 2 / (m * e ^ 2) = ħ / (e ^ 2 / (κ * ħ * c) * m * c) := by
  field_simp <;> ring

/-- `E_h = e²/(κ a₀) = α² m c²`. -/
theorem hartree_alpha (κ ħ m e c : ℝ) (hκ : κ ≠ 0) (hħ : ħ ≠ 0) (hm : m ≠ 0) (he : e ≠ 0)
    (hc : c ≠ 0) : e ^ 2 / (κ * (κ * ħ ^ 2 / (m * e ^ 2))) = (e ^ 2 / (κ * ħ * c)) ^ 2 * m * c ^ 2 := by
  field_simp <;> ring

/-- Atomic unit of velocity `α c` ≈ 2.1877 × 10⁶ m/s (α⁻¹ = 137.036). -/
theorem velocity_unit : 2.1876e6 < c / 137.036 ∧ c / 137.036 < 2.1878e6 := by
  unfold c
  constructor <;> norm_num

/-- Hydrogen ionisation energy: `E_h/2` corrected for the reduced mass `1/(1 + m_e/m_p)` with
E_h = 27.211386246 eV and m_p/m_e = 1836.15267343 gives 13.59830 eV. -/
noncomputable def ionisation_theory : ℝ := 27.211386246 / 2 / (1 + 1 / 1836.15267343)

/-- Measured hydrogen ionisation energy (13.598434 eV). -/
axiom E_ion : ℝ
axiom E_ion_bar : (pm 13.598434 0.000001).mem E_ion

/-- The non-relativistic theory misses the measurement by about 1.3 × 10⁻⁴ eV — a relative
1 × 10⁻⁵, the size of the relativistic correction `α²/4 ≈ 1.3 × 10⁻⁵`. -/
theorem ionisation_close : |ionisation_theory - E_ion| < 2e-4 := by
  obtain ⟨h1, h2⟩ := E_ion_bar
  simp only [pm] at h1 h2
  unfold ionisation_theory
  rw [abs_lt]
  constructor <;> norm_num <;> linarith

theorem relativistic_size : (1 : ℝ) / 137.036 ^ 2 / 4 < 1.4e-5 ∧ 1.3e-5 < (1 : ℝ) / 137.036 ^ 2 / 4 := by
  constructor <;> norm_num

/-- Classical electron radius `α² a₀` and reduced Compton wavelength `α a₀`, in units of `a₀`. -/
theorem small_lengths : (1 : ℝ) / 137.036 ^ 2 < 5.33e-5 ∧ (1 : ℝ) / 137.036 < 0.0073 := by
  constructor <;> norm_num

end WikiPhysics.AtomicUnits
