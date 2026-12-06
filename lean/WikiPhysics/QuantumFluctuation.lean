import WikiPhysics.Basic

/-!
# Quantum fluctuation (תנודות קוונטיות)

* **Zero-point energy from the uncertainty principle.** If ⟨x²⟩⟨p²⟩ ≥ ħ²/4, then
  ⟨p²⟩/2m + mω²⟨x²⟩/2 ≥ ħω/2 (AM–GM).
* **H₂ vibration.** x_rms = √(ħ/2μω) with ħω = 0.516 eV and μ = m_H/2: x_rms² between (8.96 pm)² and (8.97 pm)².
* **Experimental axiom (Casimir).** Bressi, Carugno, Onofrio, Ruoso, PRL 88 (2002) 041804, parallel plates:
  k_C = (1.22 ± 0.18)·10⁻²⁷ N m² in F/S = k_C/d⁴.
  The QED prediction π²ħc/240 = πhc/480 lies inside the bar; "no vacuum fluctuations" (k_C = 0) is excluded.
  Pressure at d = 1 µm: between 1.29 and 1.31 mPa.
-/

namespace WikiPhysics.QuantumFluctuation

/-- Zero-point bound: the energy of any state of the oscillator with ⟨x²⟩⟨p²⟩ ≥ ħ²/4 is at least ħω/2. -/
theorem zero_point_bound (m ω ħ X P : ℝ) (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ) (hX : 0 ≤ X) (hP : 0 ≤ P)
    (hu : ħ ^ 2 / 4 ≤ X * P) : ħ * ω / 2 ≤ P / (2 * m) + m * ω ^ 2 * X / 2 := by
  set A := P / (2 * m) with hA
  set B := m * ω ^ 2 * X / 2 with hB
  have a0 : 0 ≤ A := by positivity
  have b0 : 0 ≤ B := by positivity
  have hAB : A * B = ω ^ 2 * (X * P) / 4 := by
    rw [hA, hB]; field_simp; ring
  have hw : ω ^ 2 * (ħ ^ 2 / 4) ≤ ω ^ 2 * (X * P) := mul_le_mul_of_nonneg_left hu (sq_nonneg ω)
  have hsq : (ħ * ω / 2) ^ 2 ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
  by_contra hc
  push_neg at hc
  have h0 : 0 ≤ A + B := by linarith
  nlinarith [mul_pos hħ hω]

def hbar : ℝ := h / (2 * Real.pi)

theorem h2_zero_point :
    (8.96e-12 : ℝ) ^ 2 < 1.0545718e-34 / (2 * 8.3678e-28 * 7.8394e14) ∧
    (1.0545718e-34 : ℝ) / (2 * 8.3678e-28 * 7.8394e14) < (8.97e-12) ^ 2 := by
  constructor <;> norm_num

/-- Bressi et al. 2002, in units of 10⁻²⁷ N m². -/
axiom kC : ℝ
axiom kC_measured : (pm 1.22 0.18).mem kC

/-- Theory: π²ħc/240 = πhc/480, in units of 10⁻²⁷ N m². -/
noncomputable def kC_theory : ℝ := Real.pi * h * c / 480 * 1e27

lemma kC_theory_bounds : (1.30 : ℝ) < kC_theory ∧ kC_theory < 1.31 := by
  unfold kC_theory h c
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor <;> nlinarith

theorem casimir_within_error_bar : (pm 1.22 0.18).mem kC_theory := by
  obtain ⟨a, b⟩ := kC_theory_bounds
  constructor
  · show (1.22 : ℝ) - 0.18 ≤ kC_theory; linarith
  · show kC_theory ≤ (1.22 : ℝ) + 0.18; linarith

theorem no_fluctuations_excluded : ¬ (pm 1.22 0.18).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Pressure at 1 µm, in mPa: kC_theory·10⁻²⁷ / (10⁻⁶)⁴ · 10³. -/
theorem pressure_1um : (1.29 : ℝ) < kC_theory * 1e-27 / (1e-6) ^ 4 * 1e3 ∧
    kC_theory * 1e-27 / (1e-6) ^ 4 * 1e3 < 1.31 := by
  obtain ⟨a, b⟩ := kC_theory_bounds
  constructor <;> norm_num <;> linarith

end WikiPhysics.QuantumFluctuation
