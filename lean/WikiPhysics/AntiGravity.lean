import WikiPhysics.Basic

/-!
# Anti-gravity — antihydrogen falls down; equivalence principle; Morrison and Good arguments

* Experimental axiom 1: ALPHA-g (Nature 621, 716, 2023), gravitational acceleration of
  antihydrogen a_g = (0.75 ± 0.13 ± 0.16) g. The bar used here is TWO standard deviations of the
  quadrature sum (±0.42 g): at one standard deviation (±0.21 g) the value 1 g lies 1.2σ away and
  would be outside. With the 2σ bar: a_g = 1 g (general relativity, equivalence principle) is
  inside; a_g = −1 g (antigravity) and a_g = 0 are excluded.
* Experimental axiom 2: MICROSCOPE final result (2022), Eötvös parameter for Ti/Pt,
  η = (−1.5 ± 2.8) × 10⁻¹⁵ (statistical 2.3 and systematic 1.5 combined in quadrature, 2.75, rounded up).
  η = 0 (universality of free fall for ordinary matter) is inside.
* Theory (arithmetic): Morrison's cycle gains 2mgh per loop if antimatter fell up;
  Good's kaon argument: the gravitational potential energy of a kaon at the Earth's surface,
  m_K c² · GM/(Rc²) ≈ 0.35 eV; twice this (opposite potentials for K⁰ and K̄⁰) exceeds the K_L–K_S
  mass difference 3.48 × 10⁻⁶ eV by more than 10⁵.
-/

namespace WikiPhysics.AntiGravity

def alphaG2sigma : Bar := ⟨0.75 - 0.42, 0.75 + 0.42⟩

axiom agAntiH : ℝ
axiom agAntiH_measured : alphaG2sigma.mem agAntiH

theorem quadrature : (0.13 : ℝ)^2 + 0.16^2 ≤ 0.21^2 := by norm_num

theorem within_error_bar : alphaG2sigma.mem 1 := by
  constructor <;> norm_num [alphaG2sigma]

theorem antigravity_excluded : ¬ alphaG2sigma.mem (-1) := by
  rintro ⟨h, _⟩
  have h' : (0.75 - 0.42 : ℝ) ≤ -1 := h
  norm_num at h'

theorem no_gravity_excluded : ¬ alphaG2sigma.mem 0 := by
  rintro ⟨h, _⟩
  have h' : (0.75 - 0.42 : ℝ) ≤ 0 := h
  norm_num at h'

def microscope : Bar := ⟨-1.5e-15 - 2.8e-15, -1.5e-15 + 2.8e-15⟩

axiom etaTiPt : ℝ
axiom etaTiPt_measured : microscope.mem etaTiPt

theorem wep_within_error_bar : microscope.mem 0 := by
  constructor <;> norm_num [microscope]

/-- Morrison's cycle: photons of total energy 2mc² falling a height h gain 2mc² · gh/c² = 2mgh. -/
theorem morrison_gain (m c g h : ℝ) (hc : c ≠ 0) : 2 * m * c^2 * (g * h / c^2) = 2 * m * g * h := by
  rw [show 2 * m * c^2 * (g * h / c^2) = 2 * m * g * h * (c^2 / c^2) by ring,
    div_self (pow_ne_zero 2 hc), mul_one]

/-- Earth-surface potential GM/(Rc²) ∈ [6.95, 6.97] × 10⁻¹⁰. -/
theorem earth_potential :
    (6.95e-10 : ℝ) ≤ 3.986004418e14 / (6.371e6 * 299792458^2) ∧
    3.986004418e14 / (6.371e6 * 299792458^2) ≤ (6.97e-10 : ℝ) := by
  constructor <;> norm_num

/-- Good's argument: if K⁰ and K̄⁰ felt opposite potentials, their energy difference would be
2 × 497.6 MeV × 6.95 × 10⁻¹⁰ ≈ 0.69 eV, more than 10⁵ times the K_L–K_S mass difference 3.484 × 10⁻⁶ eV. -/
theorem good_kaon : (100000 : ℝ) * 3.484e-6 < 2 * (497.6e6 * 6.95e-10) := by norm_num

end WikiPhysics.AntiGravity
