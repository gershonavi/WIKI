import WikiPhysics.Basic

/-!
# Topological order — anyonic braiding in the ν = 1/3 quantum Hall state

* Experimental axiom: Fabry–Pérot interferometry of the ν = 1/3 state (Nakamura et al., Nature Physics
  16, 931 (2020)): braiding phase θ/2π = 0.31 ± 0.04.
* Theory: Laughlin quasiparticles of charge e/3 are abelian anyons with θ = 2π/3 — inside.
* Excluded: bosons/fermions (0), ν = 1/5 anyons (1/5) and semions (1/2).
* Worked numbers: conductance quantum e²/h, toric-code ground-state degeneracy 4 on a torus (any L),
  K-matrix determinant, topological entanglement entropies ln D, quasiparticle charge e/3.
-/

namespace WikiPhysics.TopologicalOrder

/-- Nakamura et al. 2020: θ/2π = 0.31 ± 0.04. -/
axiom theta_braid : ℝ
axiom theta_measured : (pm 0.31 0.04).mem theta_braid

theorem laughlin_within_error_bar : (pm 0.31 0.04).mem (1 / 3) := by
  constructor <;> norm_num

theorem trivial_excluded : ¬ (pm 0.31 0.04).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem fifth_excluded : ¬ (pm 0.31 0.04).mem (1 / 5) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem semion_excluded : ¬ (pm 0.31 0.04).mem (1 / 2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem conductance_quantum : 3.874e-5 < e ^ 2 / h ∧ e ^ 2 / h < 3.8741e-5 := by
  unfold e h; constructor <;> norm_num

/-- Toric code on an L × L torus: 2L² qubits, 2L² − 2 independent stabilizers → 2² = 4 ground states. -/
theorem toric_gsd (L : ℕ) (hL : 1 ≤ L) : 2 ^ (2 * L ^ 2) / 2 ^ (2 * L ^ 2 - 2) = 4 := by
  have h : 2 ≤ 2 * L ^ 2 := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k, 2 * L ^ 2 = k + 2 := ⟨2 * L ^ 2 - 2, by omega⟩
  rw [hk, Nat.add_sub_cancel, pow_add]
  have : 0 < 2 ^ k := by positivity
  rw [Nat.mul_div_cancel_left _ this]; norm_num

theorem toric_K_det : Matrix.det !![(0 : ℤ), 2; 2, 0] = -4 := by
  simp [Matrix.det_fin_two]

theorem laughlin_charge : e / 3 = 5.34058878e-20 := by unfold e; norm_num

theorem fibonacci_D : 1.902 < Real.sqrt (1 + ((1 + Real.sqrt 5) / 2) ^ 2) := by
  have h5 : 2.236 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  apply (Real.lt_sqrt (by norm_num)).mpr
  nlinarith

end WikiPhysics.TopologicalOrder
