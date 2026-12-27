import Mathlib

/-!
# Reduced mass — מסה מצומצמת

* `reciprocal`: 1/μ = 1/m₁ + 1/m₂.
* `lt_left`, `half_le`: m₁/2 ≤ μ < m₁ when 0 < m₁ ≤ m₂.
* `kinetic_split`: ½m₁v₁² + ½m₂v₂² = ½M V² + ½μ v² (one component), with V the centre-of-mass velocity.
* `inertia`: the moment of inertia of a dumb-bell about its centre of mass is μd².
* `total_mass`: m₁m₂/μ = m₁ + m₂ (gravity).
* `carts`, `collision`: the worked examples with 2 kg and 3 kg.
* `hydrogen_within_error_bar`: the Bohr formula with the reduced mass agrees with the measured ionisation
  energy of hydrogen, 13.59843 eV, within ±0.0003 eV. The bar is OURS: it is much wider than the
  experimental error and covers the relativistic and QED corrections (about 0.00015 eV) that the formula leaves out.
* `infinite_mass_excluded`: without the reduced mass, 13.605693 eV lies outside the same bar.
* `HCl_ratio_within_error_bar`: √(μ_DCl/μ_HCl) agrees with the measured ratio of harmonic wavenumbers
  2990.95/2145.16 within ±0.001 (our bar; the wavenumbers are literature values quoted from memory).
* `H_D_shift`: the H-alpha wavelengths and their difference, 0.178–0.179 nm.
-/

namespace WikiPhysics.ReducedMassTwoBody

noncomputable section

/-- reduced mass of two bodies -/
def mu (m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂)

theorem reciprocal (m₁ m₂ : ℝ) (h1 : 0 < m₁) (h2 : 0 < m₂) :
    1 / mu m₁ m₂ = 1 / m₁ + 1 / m₂ := by
  have h3 : m₁ + m₂ ≠ 0 := by positivity
  have h1' := h1.ne'
  have h2' := h2.ne'
  unfold mu
  rw [one_div_div, div_add_div _ _ h1' h2']
  congr 1
  ring

theorem lt_left (m₁ m₂ : ℝ) (h1 : 0 < m₁) (h2 : 0 < m₂) : mu m₁ m₂ < m₁ := by
  unfold mu
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos h1 h1]

theorem half_le (m₁ m₂ : ℝ) (h1 : 0 < m₁) (h12 : m₁ ≤ m₂) : m₁ / 2 ≤ mu m₁ m₂ := by
  have h2 : 0 < m₂ := lt_of_lt_of_le h1 h12
  unfold mu
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg h1.le (sub_nonneg.mpr h12)]

theorem kinetic_split (m₁ m₂ v₁ v₂ : ℝ) (h : m₁ + m₂ ≠ 0) :
    m₁ * v₁ ^ 2 / 2 + m₂ * v₂ ^ 2 / 2 =
      (m₁ + m₂) * ((m₁ * v₁ + m₂ * v₂) / (m₁ + m₂)) ^ 2 / 2 + mu m₁ m₂ * (v₁ - v₂) ^ 2 / 2 := by
  unfold mu
  first | (field_simp; ring) | field_simp

theorem inertia (m₁ m₂ d : ℝ) (h : m₁ + m₂ ≠ 0) :
    m₁ * (m₂ / (m₁ + m₂) * d) ^ 2 + m₂ * (m₁ / (m₁ + m₂) * d) ^ 2 = mu m₁ m₂ * d ^ 2 := by
  unfold mu
  first | (field_simp; ring) | field_simp

theorem total_mass (m₁ m₂ : ℝ) (h1 : 0 < m₁) (h2 : 0 < m₂) :
    m₁ * m₂ / mu m₁ m₂ = m₁ + m₂ := by
  have h3 : m₁ + m₂ ≠ 0 := by positivity
  have h4 : m₁ * m₂ ≠ 0 := by positivity
  unfold mu
  rw [div_div_eq_mul_div, mul_comm (m₁ * m₂) (m₁ + m₂), mul_div_assoc, div_self h4, mul_one]

theorem carts : mu 2 3 = 1.2 ∧ (120 : ℝ) / mu 2 3 = 10 ^ 2 := by
  unfold mu; constructor <;> norm_num

theorem collision :
    (2 : ℝ) * 5 ^ 2 / 2 = 25 ∧ (5 : ℝ) * 2 ^ 2 / 2 = 10 ∧ mu 2 3 * 5 ^ 2 / 2 = 15 ∧
      mu 2 3 * 5 ^ 2 / 2 * (1 - 0.5 ^ 2) = 11.25 := by
  unfold mu; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- ionisation energy from the Bohr formula with reduced mass, in eV -/
def hydrogenEnergy : ℝ := 13.605693 * (1 / (1 + 1 / 1836.152673))

/-- measured ionisation energy of hydrogen (eV) -/
axiom measuredHydrogen : ℝ
axiom measuredHydrogen_bar : |measuredHydrogen - 13.59843| ≤ 0.0001

theorem hydrogen_within_error_bar : |hydrogenEnergy - measuredHydrogen| ≤ 0.0003 := by
  have h := abs_le.mp measuredHydrogen_bar
  have h1 : (13.59828 : ℝ) < hydrogenEnergy := by unfold hydrogenEnergy; norm_num
  have h2 : hydrogenEnergy < 13.59829 := by unfold hydrogenEnergy; norm_num
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem infinite_mass_excluded : 0.0003 < |(13.605693 : ℝ) - measuredHydrogen| := by
  have h := abs_le.mp measuredHydrogen_bar
  rw [lt_abs]
  left
  linarith [h.1, h.2]

/-- measured ratio of the harmonic wavenumbers of HCl and DCl -/
axiom measuredRatio : ℝ
axiom measuredRatio_bar : |measuredRatio - 2990.95 / 2145.16| ≤ 0.0005

theorem HCl_ratio_within_error_bar :
    |Real.sqrt (mu 2.01410 34.96885 / mu 1.00783 34.96885) - measuredRatio| ≤ 0.001 := by
  have h := abs_le.mp measuredRatio_bar
  have h1 : (1.3942 : ℝ) < Real.sqrt (mu 2.01410 34.96885 / mu 1.00783 34.96885) := by
    rw [Real.lt_sqrt (by norm_num)]; unfold mu; norm_num
  have h2 : Real.sqrt (mu 2.01410 34.96885 / mu 1.00783 34.96885) < 1.3944 := by
    rw [Real.sqrt_lt' (by norm_num)]; unfold mu; norm_num
  have h3 : (1.3942 : ℝ) < 2990.95 / 2145.16 := by norm_num
  have h4 : (2990.95 : ℝ) / 2145.16 < 1.3944 := by norm_num
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- H-alpha wavelength in nm for nuclear mass r (in electron masses), Bohr formula -/
def Halpha (r : ℝ) : ℝ := 36 / (5 * 0.010973731568 * (1 / (1 + 1 / r)))

theorem H_D_shift :
    (656.469 : ℝ) < Halpha 1836.152673 ∧ Halpha 1836.152673 < 656.470 ∧
      (656.291 : ℝ) < Halpha 3670.482967 ∧ Halpha 3670.482967 < 656.292 ∧
      (0.178 : ℝ) < Halpha 1836.152673 - Halpha 3670.482967 ∧
      Halpha 1836.152673 - Halpha 3670.482967 < 0.179 := by
  unfold Halpha
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem exotic :
    (185.84 : ℝ) < mu 206.768283 1836.152673 ∧ mu 206.768283 1836.152673 < 185.85 ∧ mu 1 1 = 1 / 2 := by
  unfold mu
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end

end WikiPhysics.ReducedMassTwoBody
