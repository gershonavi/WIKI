import WikiPhysics.Basic

/-!
# Quantum superposition — סופרפוזיציה קוונטית

* `linear`: a combination of two solutions of iħψ' = Hψ is a solution (H a linear map on a normed space).
* `superposition_vs_mixture`: for (3/5, 4/5) the amplitude rule gives 49/50, the mixture rule 1/2; `phase_matters`: with 4i/5
  it is 1/2.
* `interference_identity`: ½|α+β|² = ½(|α|²+|β|²) + Re(α*β), in components.
* `interferometer`: |(1 + e^{iφ})/2|² = cos²(φ/2), in components; `partial_overlap`: 0.7 and 0.3 for overlap 0.4.
* `deutsch`: the interferometer version of Deutsch's algorithm, by cases.
* `box_period`, `de_broglie`: the worked numbers; `decoherence`: 0.9^100 < 3e-5.

**Experimental axiom**: the anticorrelation parameter of single photons on a beam splitter, α = 0.18 ± 0.06 (Grangier, Roger and
Aspect 1986, published one-standard-deviation bar). `classical_wave_excluded`: α ≥ 1, required of every classical wave, is outside
the bar, even at ten times its width.

**Not checked:** the inequality α ≥ 1 for classical waves is stated and not proved; the visibility and the table of experiments
are not used.
-/

namespace WikiPhysics.QuantumSuperposition

noncomputable section

theorem linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (H : E →ₗ[ℂ] E) (a b k : ℂ)
    (f g : ℝ → E) (f' g' : E) (t : ℝ) (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (ef : k • f' = H (f t)) (eg : k • g' = H (g t)) :
    HasDerivAt (fun s => a • f s + b • g s) (a • f' + b • g') t ∧
      k • (a • f' + b • g') = H (a • f t + b • g t) := by
  refine ⟨(hf.const_smul a).add (hg.const_smul b), ?_⟩
  rw [map_add, map_smul, map_smul, ← ef, ← eg, smul_add, smul_comm k a, smul_comm k b]

theorem superposition_vs_mixture :
    ((3 / 5 + 4 / 5 : ℝ) ^ 2) / 2 = 49 / 50 ∧ (9 / 25 : ℝ) * (1 / 2) + 16 / 25 * (1 / 2) = 1 / 2 ∧
    (3 / 5 : ℝ) ^ 2 = 0.36 ∧ (4 / 5 : ℝ) ^ 2 = 0.64 := by norm_num

theorem phase_matters : ((3 / 5 : ℝ) ^ 2 + (4 / 5) ^ 2) / 2 = 1 / 2 := by norm_num

theorem interference_identity (a b c d : ℝ) :
    ((a + c) ^ 2 + (b + d) ^ 2) / 2 = ((a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2)) / 2 + (a * c + b * d) := by ring

theorem interferometer (φ : ℝ) : ((1 + Real.cos φ) / 2) ^ 2 + (Real.sin φ / 2) ^ 2 = Real.cos (φ / 2) ^ 2 := by
  have h1 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have h2 := Real.sin_sq_add_cos_sq φ
  have h3 : ((1 + Real.cos φ) / 2) ^ 2 + (Real.sin φ / 2) ^ 2 = (1 + Real.cos φ) / 2 := by
    linear_combination h2 / 4
  rw [h3, h1]; ring

theorem sixty_degrees : Real.cos ((Real.pi / 3) / 2) ^ 2 = 3 / 4 := by
  rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem partial_overlap : (1 + 0.4 : ℝ) / 2 = 0.7 ∧ (1 - 0.4 : ℝ) / 2 = 0.3 := by norm_num

theorem deutsch : ∀ a b : Bool,
    let s : Bool → ℚ := fun x => if x then -1 else 1
    ((s a + s b) / 2) ^ 2 = if a = b then 1 else 0 := by
  intro a b; cases a <;> cases b <;> norm_num

theorem box_period : |4.135667 / (3 * 0.37603) - (3.666 : ℝ)| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem de_broglie : |h / (25000 * 1.66053907e-27 * 300) * 1e14 - 5.32| < 0.01 := by
  unfold h; rw [abs_lt]; constructor <;> norm_num

theorem decoherence : (0.9 : ℝ) ^ 100 < 3e-5 := by norm_num

/-- anticorrelation parameter of single photons -/
axiom alpha_GRA : ℝ
/-- Grangier, Roger, Aspect 1986: 0.18 ± 0.06 -/
axiom alpha_GRA_bar : (pm 0.18 0.06).mem alpha_GRA

theorem classical_wave_excluded : ¬ (1 ≤ alpha_GRA) ∧ (0.18 : ℝ) + 10 * 0.06 < 1 := by
  obtain ⟨_, b⟩ := alpha_GRA_bar
  simp only [pm] at b
  constructor
  · intro h; linarith
  · norm_num

end

end WikiPhysics.QuantumSuperposition
