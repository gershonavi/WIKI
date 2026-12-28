import Mathlib

/-!
# Exciton — אקסיטון

* `gaas_within_error_bar`: the hydrogen-like formula with ε = 12.8, m_e = 0.067, m_h = 0.2 agrees with the measured
  binding energy of GaAs (axiom: 4.2 meV) within 0.3 meV. The bar is OURS: the hole mass is an average over the heavy and
  light bands, and published binding energies spread by about this amount.
* `gaas_radius`: 13.4–13.6 nm.
* `scaling`: replacing e² by e²/ε divides the energy m e⁴ by ε² and multiplies the radius 1/(m e²) by ε.
* `two_dimensional`: 1/(1 − 1/2)² = 4.
* `cu2o_series`: E₂, E₃, E₄ and the binding energy for n = 25.
* `rydberg_radius`: the n = 25 radius.
* `davydov`: the vectors (1, ±1) are eigenvectors of [[E₀, J], [J, E₀]] with eigenvalues E₀ ± J.
* `forster`, `brus`: the remaining numbers.

The Cu₂O parameters (92 meV, 0.23, 1.11 nm) and the CdSe parameters are literature values quoted from memory.
* `bohr_radius_rule`: k/r² = μv²/r and μvr = nħ give μ·k·r = (nħ)²; `ionising_field`, `diffusion_length`: the added worked examples.
-/

namespace WikiPhysics.ExcitonBasics

noncomputable section

def redMass (a b : ℝ) : ℝ := a * b / (a + b)
/-- binding energy in meV -/
def bindingEnergy (μ ε : ℝ) : ℝ := 13605.693 * μ / ε ^ 2
/-- radius in nm -/
def radius (μ ε : ℝ) : ℝ := ε / μ * 0.0529177

theorem scaling (m e2 ε : ℝ) (hm : m ≠ 0) (he : e2 ≠ 0) (hε : ε ≠ 0) :
    m * (e2 / ε) ^ 2 = m * e2 ^ 2 / ε ^ 2 ∧ 1 / (m * (e2 / ε)) = ε * (1 / (m * e2)) := by
  constructor
  · rw [div_pow, mul_div_assoc]
  · first | (field_simp; done) | (field_simp; ring)

/-- measured exciton binding energy of GaAs, meV -/
axiom measuredGaAs : ℝ
axiom measuredGaAs_bar : |measuredGaAs - 4.2| ≤ 0.2

theorem gaas_value :
    (4.16 : ℝ) < bindingEnergy (redMass 0.067 0.2) 12.8 ∧ bindingEnergy (redMass 0.067 0.2) 12.8 < 4.17 := by
  unfold bindingEnergy redMass; constructor <;> norm_num

theorem gaas_within_error_bar : |bindingEnergy (redMass 0.067 0.2) 12.8 - measuredGaAs| ≤ 0.3 := by
  have h := abs_le.mp measuredGaAs_bar
  obtain ⟨h1, h2⟩ := gaas_value
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem gaas_radius :
    (13.4 : ℝ) < radius (redMass 0.067 0.2) 12.8 ∧ radius (redMass 0.067 0.2) 12.8 < 13.6 := by
  unfold radius redMass; constructor <;> norm_num

theorem two_dimensional : (1 : ℝ) / (1 - 1 / 2) ^ 2 = 4 := by norm_num

def cu2o (n : ℝ) : ℝ := 2172.1 - 92 / (n - 0.23) ^ 2

theorem cu2o_series :
    |cu2o 2 - 2142.7| < 0.05 ∧ |cu2o 3 - 2160.1| < 0.05 ∧ |cu2o 4 - 2165.6| < 0.05 ∧
      (0.149 : ℝ) < 92 / (25 - 0.23) ^ 2 ∧ (92 : ℝ) / (25 - 0.23) ^ 2 < 0.151 := by
  unfold cu2o
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem rydberg_radius :
    (1039 : ℝ) < 1.11 / 2 * (3 * 25 ^ 2 - 2) ∧ (1.11 : ℝ) / 2 * (3 * 25 ^ 2 - 2) < 1040 := by norm_num

theorem davydov (E J : ℝ) :
    (E * 1 + J * 1 = (E + J) * 1 ∧ J * 1 + E * 1 = (E + J) * 1) ∧
      (E * 1 + J * (-1) = (E - J) * 1 ∧ J * 1 + E * (-1) = (E - J) * (-1)) := by
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

theorem forster : (1 : ℝ) / (1 + 2 ^ 6) = 1 / 65 ∧ (1 : ℝ) / (1 + 1 ^ 6) = 1 / 2 := by norm_num

theorem brus_aux (P k c lo hi klo khi clo chi : ℝ) (h1 : 9.8690 < P) (h2 : P < 9.8697)
    (hk0 : 0 < klo) (hk1 : klo < k) (hk2 : k < khi) (hc1 : clo < c) (hc2 : c < chi)
    (hlo : lo ≤ 1.74 + 9.8690 * klo - chi) (hhi : 1.74 + 9.8697 * khi - clo ≤ hi) :
    lo < 1.74 + P * k - c ∧ 1.74 + P * k - c < hi := by
  have hk : 0 < k := lt_trans hk0 hk1
  have a1 : 9.8690 * klo < P * k := mul_lt_mul'' h1 hk1 (by norm_num) hk0.le
  have a2 : P * k < 9.8697 * khi := mul_lt_mul'' h2 hk2 (by linarith) hk.le
  constructor <;> linarith

/-- Brus formula for CdSe (energies in eV) at R = 2 nm and R = 3 nm -/
theorem brus :
    ((2.549 : ℝ) < 1.74 + Real.pi ^ 2 * (0.0381 / (0.1009 * 2 ^ 2)) - 1.786 * 1.44 / (10.6 * 2) ∧
      1.74 + Real.pi ^ 2 * (0.0381 / (0.1009 * 2 ^ 2)) - 1.786 * 1.44 / (10.6 * 2) < 2.553) ∧
    ((2.071 : ℝ) < 1.74 + Real.pi ^ 2 * (0.0381 / (0.1009 * 3 ^ 2)) - 1.786 * 1.44 / (10.6 * 3) ∧
      1.74 + Real.pi ^ 2 * (0.0381 / (0.1009 * 3 ^ 2)) - 1.786 * 1.44 / (10.6 * 3) < 2.075) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (9.8690 : ℝ) < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  constructor
  · exact brus_aux _ _ _ _ _ 0.0944 0.0945 0.1213 0.1214 q1 q2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact brus_aux _ _ _ _ _ 0.0419 0.0420 0.0808 0.0809 q1 q2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem bohr_radius_rule (k μ v r L : ℝ) (hr : r ≠ 0) (h1 : k / r ^ 2 = μ * v ^ 2 / r) (h2 : μ * v * r = L) :
    μ * k * r = L ^ 2 := by
  have h3 : k = μ * v ^ 2 * r := by
    have h4 : k / r ^ 2 * r ^ 2 = μ * v ^ 2 / r * r ^ 2 := by rw [h1]
    have h5 : k / r ^ 2 * r ^ 2 = k := div_mul_cancel₀ k (pow_ne_zero 2 hr)
    have h6 : μ * v ^ 2 / r * r ^ 2 = μ * v ^ 2 * r := by
      first | (field_simp; done) | (field_simp; ring)
    rw [h5, h6] at h4; exact h4
  rw [h3, ← h2]; ring

theorem ionising_field : (3.0e5 : ℝ) < 4.17e-3 / 13.5e-9 ∧ (4.17e-3 : ℝ) / 13.5e-9 < 3.1e5 := by constructor <;> norm_num

theorem diffusion_length : (1e-3 : ℝ) * 1e-9 = (1e-6) ^ 2 := by norm_num

end

end WikiPhysics.ExcitonBasics
