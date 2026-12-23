import WikiPhysics.Basic

/-!
# Adiabatic theorem — sudden quench, Landau–Zener, Born–Oppenheimer scale

* Experimental axiom: the proton-to-electron mass ratio, CODATA 2018,
  m_p/m_e = 1836.152 673 43 ± 0.000 000 11.
* Propagated bar: the Born–Oppenheimer (adiabatic) small parameter for nuclear vibration,
  ħω_vib/E_el ~ (m_e/m_p)^{1/2}, lies in [0.02333, 0.02334]. This propagates the axiom's bar; it is
  an order-of-magnitude scale, not a precision prediction.
* Theory (algebra, no data): for a sudden change ω₀ → ω₁ of a harmonic oscillator, the probability
  to stay in the ground state is 2√(ω₀ω₁)/(ω₀+ω₁) ≤ 1 (equality only for ω₁ = ω₀); for ω₁ = 2ω₀
  (spring constant ×4) it is 2√2/3 ∈ [0.9428, 0.9429]. The adiabatic limit gives probability 1.
* Landau–Zener worked example: coupling a = h·1 MHz, sweep α = h·10 MHz/µs give Γ = 2π·0.1.
* Isotope check (arithmetic): √(m_D/m_H) = 1.41367 (atomic masses, AME), while the tabulated
  harmonic constants ω_e(H₂)/ω_e(D₂) = 4401.21/3115.50 = 1.41268. The relative difference,
  7·10⁻⁴, is of the order of m_e/m_p, the size of the corrections to the adiabatic approximation.
-/

namespace WikiPhysics.AdiabaticTheorem

def codataMpMe : Bar := ⟨1836.15267343 - 0.00000011, 1836.15267343 + 0.00000011⟩

axiom mpOverMe : ℝ
axiom mpOverMe_measured : codataMpMe.mem mpOverMe

/-- ε = (m_e/m_p)^{1/2} satisfies 0.02333² r ≤ 1 ≤ 0.02334² r, i.e. 0.02333 ≤ ε ≤ 0.02334. -/
theorem bo_parameter (r : ℝ) (hr : codataMpMe.mem r) :
    (0.02333 : ℝ) ^ 2 * r ≤ 1 ∧ 1 ≤ (0.02334 : ℝ) ^ 2 * r := by
  obtain ⟨h1, h2⟩ := hr
  have h1' : (1836.15267343 - 0.00000011 : ℝ) ≤ r := h1
  have h2' : r ≤ (1836.15267343 + 0.00000011 : ℝ) := h2
  constructor <;> nlinarith

theorem measured_bo_parameter :
    (0.02333 : ℝ) ^ 2 * mpOverMe ≤ 1 ∧ 1 ≤ (0.02334 : ℝ) ^ 2 * mpOverMe :=
  bo_parameter _ mpOverMe_measured

/-- Sudden-quench survival probability never exceeds one. -/
theorem quench_le_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 * Real.sqrt (a * b) / (a + b) ≤ 1 := by
  rw [div_le_one (by linarith)]
  have h := Real.sqrt_le_sqrt (show a * b ≤ ((a + b) / 2) ^ 2 by nlinarith [sq_nonneg (a - b)])
  rw [Real.sqrt_sq (by linarith)] at h
  linarith

/-- Spring constant ×4 means ω₁ = 2ω₀: survival probability 2√2/3. -/
theorem quench_factor_two :
    (0.9428 : ℝ) ≤ 2 * Real.sqrt 2 / 3 ∧ 2 * Real.sqrt 2 / 3 ≤ (0.9429 : ℝ) := by
  have h1 : (1.4142 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 ≤ (1.41435 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  constructor <;> linarith

theorem landau_zener_gamma :
    (0.6283 : ℝ) ≤ 2 * Real.pi * 0.1 ∧ 2 * Real.pi * 0.1 ≤ (0.6284 : ℝ) := by
  have h1 := Real.pi_gt_3141592
  have h2 := Real.pi_lt_3141593
  constructor <;> linarith

theorem isotope_ratio_difference :
    (6.9e-4 : ℝ) ≤ 1 - (4401.21 / 3115.50) / 1.4136703 ∧
    1 - (4401.21 / 3115.50 : ℝ) / 1.4136703 ≤ 7.1e-4 := by
  constructor <;> norm_num

theorem isotope_mass_ratio :
    (1.41367 : ℝ) ^ 2 ≤ 2.01410177812 / 1.00782503223 ∧
    (2.01410177812 / 1.00782503223 : ℝ) ≤ 1.41368 ^ 2 := by
  constructor <;> norm_num

end WikiPhysics.AdiabaticTheorem
