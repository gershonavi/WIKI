import WikiPhysics.Basic

/-!
# Cavity quantum electrodynamics (אלקטרודינמיקה קוונטית של מהודים)

**No experimental axiom.** The article's numbers (vacuum field of a microwave cavity, an
order-of-magnitude coupling with an assumed Rydberg dipole, a Purcell factor) are
illustrations, not comparisons with a published measurement. Exact checks of the
Jaynes–Cummings model (`ħ = 1`):
* in the manifold `{|e,n⟩, |g,n+1⟩}` the Hamiltonian is
  `[[ω_a + nω_c, g√(n+1)], [g√(n+1), (n+1)ω_c]]` (energies measured from `|g,0⟩`, atom
  energy `ω_a`); its eigenvalues are
  `(n + ½)ω_c + ω_a/2 ± ½√(Δ² + 4g²(n+1))` with `Δ = ω_a − ω_c`
  (shown as roots of the characteristic polynomial);
* on resonance the splitting is `2g√(n+1)`; for `n = 0` the vacuum Rabi splitting `2g`;
* resonant evolution `cos²(gt) + sin²(gt) = 1`; at `gt = π/4` the populations are `½, ½`
  (Bell state) and at `gt = π/2` the excitation has been swapped completely;
* Purcell factor `3Q(λ/n)³/(4π²V)` for `Q = 10⁴` and `V = (λ/n)³`: between 759 and 761.
-/

namespace WikiPhysics.CavityQED

open Real

theorem jc_eigen (ωa ωc g : ℝ) (n : ℕ) (s : ℝ) (hs : s ^ 2 = (ωa - ωc) ^ 2 + 4 * g ^ 2 * (n + 1)) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) :
    let E := (n + 1 / 2) * ωc + ωa / 2 + σ * s / 2
    (ωa + n * ωc - E) * ((n + 1) * ωc - E) - (g * Real.sqrt (n + 1)) ^ 2 = 0 := by
  intro E
  have h1 : Real.sqrt ((n:ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  simp only [E]
  rw [mul_pow, h1]
  have : σ ^ 2 * s ^ 2 = (ωa - ωc) ^ 2 + 4 * g ^ 2 * (n + 1) := by rw [hσ2, hs]; ring
  nlinarith [this]

theorem resonant_splitting (g : ℝ) (n : ℕ) (hg : 0 ≤ g) :
    Real.sqrt (0 ^ 2 + 4 * g ^ 2 * (n + 1)) = 2 * g * Real.sqrt (n + 1) := by
  have h : (0:ℝ) ^ 2 + 4 * g ^ 2 * (n + 1) = (2 * g) ^ 2 * (n + 1) := by ring
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem probability (g t : ℝ) : Real.cos (g * t) ^ 2 + Real.sin (g * t) ^ 2 = 1 := by
  rw [add_comm]; exact Real.sin_sq_add_cos_sq _

theorem bell_quarter : Real.cos (π / 4) ^ 2 = 1 / 2 := by
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem swap_half : Real.cos (π / 2) ^ 2 = 0 := by rw [Real.cos_pi_div_two]; norm_num

theorem purcell_example : (759:ℝ) < 3 * 1e4 / (4 * π ^ 2) ∧ 3 * 1e4 / (4 * π ^ 2) < 761 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp1 : (3.1415:ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hp2 : π ^ 2 < (3.1416:ℝ) ^ 2 := by nlinarith
  have hpos : (0:ℝ) < 4 * π ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end WikiPhysics.CavityQED
