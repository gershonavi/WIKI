import WikiPhysics.Basic

/-!
# Measurement in quantum mechanics (מדידה במכניקת הקוונטים)

* Qubit in Bloch form ρ = ½(I + r·σ): tr ρ = 1, ⟨σ_z⟩ = r_z, det ρ = (1 − |r|²)/4,
  so ρ ≥ 0 exactly when |r| ≤ 1.
* Born rule for α = cos(θ/2), β = sin(θ/2): |α|² + |β|² = 1.
* Lüders rule for a pure state: |i⟩⟨i|ψ⟩⟨ψ|i⟩⟨i| / |⟨i|ψ⟩|² = |i⟩⟨i|.
* Pauli commutator [σ_x, σ_y] = 2iσ_z.
* Unambiguous discrimination of |0⟩ and |+⟩: the optimal POVM weight c = 2 − √2 makes
  the inconclusive element singular; success probability 1 − cos(π/4) ≈ 0.293.
* Harmonic-oscillator ground state saturates σ_x σ_p = ħ/2; level spacing ħω.
* Fuchs–van de Graaf for |0⟩, |+⟩; entropy of the maximally mixed qubit is one bit.
* Dephasing channel: Kraus completeness, coherence multiplied by 1 − 2p.
* Aspect, Grangier, Roger (1982): S = 2.697 ± 0.015; the quantum prediction for their
  apparatus, 2.70, is inside the bar; every local hidden-variable model (S ≤ 2) is excluded.
-/

namespace WikiPhysics.MeasurementQuantumMechanics

open Real

/-! ## Qubit states in Bloch form -/

/-- Diagonal entries (1 ± r_z)/2 sum to one: the trace is 1. -/
theorem bloch_trace (rz : ℝ) : (1 + rz) / 2 + (1 - rz) / 2 = 1 := by ring

/-- ⟨σ_z⟩ = ρ₀₀ − ρ₁₁ = r_z. -/
theorem bloch_sigma_z (rz : ℝ) : (1 + rz) / 2 - (1 - rz) / 2 = rz := by ring

/-- det ρ = ρ₀₀ρ₁₁ − |ρ₀₁|², with |ρ₀₁|² = (r_x² + r_y²)/4. -/
theorem bloch_det (rx ry rz : ℝ) :
    (1 + rz) / 2 * ((1 - rz) / 2) - (rx ^ 2 + ry ^ 2) / 4
      = (1 - (rx ^ 2 + ry ^ 2 + rz ^ 2)) / 4 := by ring

/-- The eigenvalues (1 ± r)/2 have sum 1 and product (1 − r²)/4 = det ρ. -/
theorem bloch_eigen (r : ℝ) :
    (1 + r) / 2 + (1 - r) / 2 = 1 ∧ (1 + r) / 2 * ((1 - r) / 2) = (1 - r ^ 2) / 4 := by
  constructor <;> ring

/-- The smaller eigenvalue is non-negative exactly inside the unit ball. -/
theorem bloch_positive (r : ℝ) : 0 ≤ (1 - r) / 2 ↔ r ≤ 1 := by
  constructor <;> intro h <;> linarith

/-! ## Born rule and Lüders rule -/

theorem born_normalized (θ : ℝ) : cos (θ / 2) ^ 2 + sin (θ / 2) ^ 2 = 1 := cos_sq_add_sin_sq _

/-- After outcome i the pure state |ψ⟩ becomes |i⟩: the scalar ⟨i|ψ⟩⟨ψ|i⟩ / |⟨i|ψ⟩|² is 1. -/
theorem luders_pure (c : ℂ) (hc : c ≠ 0) :
    c * (starRingEnd ℂ) c / (Complex.normSq c : ℂ) = 1 := by
  rw [Complex.mul_conj]
  exact div_self (by exact_mod_cast (Complex.normSq_pos.mpr hc).ne')

/-! ## Pauli matrices -/

def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem pauli_commutator : σx * σy - σy * σx = (2 * Complex.I) • σz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σx, σy, σz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem pauli_sq : σz * σz = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σz, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Unambiguous discrimination of |0⟩ and |+⟩ -/

/-- Overlap of |0⟩ and |+⟩: Bloch vectors 90° apart, |⟨0|+⟩| = cos(π/4) = √2/2. -/
theorem overlap : cos (π / 4) = √2 / 2 := cos_pi_div_four

/-- Optimal weight c = 1/(1 + |⟨ψ|φ⟩|) = 2 − √2. -/
theorem weight_opt : (2 - √2) * (1 + √2 / 2) = 1 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (-1 / 2) * hs

/-- With that weight the smallest eigenvalue of E_? = (1 − c)I + (c/2)(σ_x + σ_z),
namely 1 − c − c·√2/2, is exactly zero: c cannot be larger. -/
theorem inconclusive_singular : 1 - (2 - √2) - (2 - √2) * (√2 / 2) = 0 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 2) * hs

/-- Success probability c·|⟨1|+⟩|² = c/2 = 1 − |⟨ψ|φ⟩|. -/
theorem success_prob : (2 - √2) / 2 = 1 - cos (π / 4) := by
  rw [cos_pi_div_four]; ring

theorem success_value : 0.292 < 1 - cos (π / 4) ∧ 1 - cos (π / 4) < 0.293 := by
  rw [cos_pi_div_four]
  have h1 : (1.414 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 < 1.416 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-! ## Harmonic oscillator -/

/-- Ground state: σ_x² = ħ/(2mω), σ_p² = mωħ/2, so σ_x²σ_p² = (ħ/2)² — equality in
Kennard's bound. -/
theorem ground_state_saturates (ħ m ω : ℝ) (hm : m ≠ 0) (hω : ω ≠ 0) :
    ħ / (2 * m * ω) * (m * ω * ħ / 2) = (ħ / 2) ^ 2 := by
  field_simp
  ring

theorem level_spacing (ħ ω : ℝ) (n : ℕ) :
    ħ * ω * ((n + 1 : ℝ) + 1 / 2) - ħ * ω * ((n : ℝ) + 1 / 2) = ħ * ω := by ring

/-! ## Distinguishability -/

/-- |0⟩ and |+⟩: fidelity ½, trace distance √(1 − F) = √2/2 (pure states). -/
theorem trace_distance_pure : (√2 / 2) ^ 2 = 1 - 1 / 2 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4) * hs

/-- Lower Fuchs–van de Graaf bound 1 − √F ≤ T, with √F = √2/2. -/
theorem fvdg_lower : 1 - √2 / 2 ≤ √2 / 2 := by
  have : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- Maximally mixed qubit: S = −2·(½ log₂ ½) = 1 bit. -/
theorem entropy_max_mixed :
    -((1 / 2 : ℝ) * logb 2 (1 / 2) + (1 / 2) * logb 2 (1 / 2)) = 1 := by
  have : logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  rw [this]; ring

/-- A pure state has eigenvalues 1, 0: entropy −1·log 1 = 0. -/
theorem entropy_pure : -((1 : ℝ) * logb 2 1) = 0 := by simp

/-! ## Decoherence: dephasing channel -/

/-- Kraus operators K₀ = √(1−p) I, K₁ = √p σ_z: K₀†K₀ + K₁†K₁ = ((1−p) + p) I = I. -/
theorem dephasing_complete (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    √(1 - p) ^ 2 + √p ^ 2 = 1 := by
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt h0]; ring

/-- Populations unchanged; the off-diagonal element picks up (1 − p) − p. -/
theorem dephasing_coherence (p c : ℝ) : (1 - p) * c + p * (-c) = (1 - 2 * p) * c := by ring

theorem dephasing_population (p a : ℝ) : (1 - p) * a + p * a = a := by ring

/-! ## Aspect, Grangier, Roger (1982) -/

/-- Measured CHSH combination with two-channel polarisers (Phys. Rev. Lett. 49, 91). -/
axiom S_AGR : ℝ
axiom S_AGR_bar : (pm 2.697 0.015).mem S_AGR

/-- Quantum prediction for the actual polariser efficiencies and solid angles. -/
theorem quantum_within_error_bar : (pm 2.697 0.015).mem 2.70 := by
  unfold Bar.mem pm; norm_num

/-- Every local hidden-variable model gives |S| ≤ 2: excluded. -/
theorem local_models_excluded : ¬ (pm 2.697 0.015).mem 2 := by
  unfold Bar.mem pm; norm_num

theorem measured_above_local : 2 < S_AGR := by
  have := S_AGR_bar; unfold Bar.mem pm at this; linarith [this.1]

/-- The measured value also respects Tsirelson's bound 2√2. -/
theorem below_tsirelson : S_AGR < 2 * √2 := by
  have := S_AGR_bar; unfold Bar.mem pm at this
  have h1 : (1.414 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith [this.2]

end WikiPhysics.MeasurementQuantumMechanics
