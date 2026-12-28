import WikiPhysics.Basic

/-!
# Donors in semiconductors (תורם)

Theory: the hydrogen scaling `E = Ry (m*/m)/ε²`, `a = a₀ ε/(m*/m)`.

Data (axioms, meV): a silicon donor in GaAs, 5.84; P, As, Sb, Bi in silicon, 45.58, 53.77, 42.71, 71.00.
The sources (cond-mat/0204356; arXiv:1407.8224, table I) give no errors. Bars are **ours**: ± 0.11 for GaAs (the size of the
published central-cell correction of a sulphur donor) and ± 0.1 for silicon.

* `gaas_within_error_bar`: the hydrogen model lies in the GaAs bar;
* `hydrogen_model_outside_error_bar`: no single number fits both P and As in silicon;
* `six_valleys`: with coupling −Δ between all pairs of valleys (and on each) the uniform combination is shifted by −6Δ,
  a combination with zero sum is not shifted;
* `ionisation_quadratic`, `room`, `freeze_out`: the ionisation equilibrium and its two worked examples (n₁ is an input);
* `mott`: the product `n^(1/3) a` for Si:P, stated for its cube.

Not checked: the anisotropic calculation of Kohn and Luttinger, the value of N_c, the Mott criterion itself.
-/

namespace WikiPhysics.DonorImpurity

noncomputable section

def Eh (mr eps : ℝ) : ℝ := 13605.7 * mr / eps ^ 2

axiom E_GaAs : ℝ
axiom E_GaAs_bar : (pm 5.84 0.11).mem E_GaAs

theorem gaas_within_error_bar : (pm 5.84 0.11).mem (Eh 0.0665 12.56) := by
  constructor
  · show (5.84 : ℝ) - 0.11 ≤ Eh 0.0665 12.56
    unfold Eh; norm_num
  · show Eh 0.0665 12.56 ≤ (5.84 : ℝ) + 0.11
    unfold Eh; norm_num

theorem gaas_radius : (9.99 : ℝ) < 0.0529177 * 12.56 / 0.0665 ∧ (0.0529177 * 12.56 / 0.0665 : ℝ) < 10.0 := by
  constructor <;> norm_num

axiom E_P : ℝ
axiom E_P_bar : (pm 45.58 0.1).mem E_P
axiom E_As : ℝ
axiom E_As_bar : (pm 53.77 0.1).mem E_As

theorem hydrogen_model_outside_error_bar : ¬ ∃ E : ℝ, (pm 45.58 0.1).mem E ∧ (pm 53.77 0.1).mem E := by
  rintro ⟨E, ⟨_, h1⟩, ⟨h2, _⟩⟩
  have h1' : E ≤ (45.58 : ℝ) + 0.1 := h1
  have h2' : (53.77 : ℝ) - 0.1 ≤ E := h2
  norm_num at h1' h2'
  linarith

theorem measured_differ : E_P < E_As := by
  have h1 : E_P ≤ (45.58 : ℝ) + 0.1 := E_P_bar.2
  have h2 : (53.77 : ℝ) - 0.1 ≤ E_As := E_As_bar.1
  norm_num at h1 h2
  linarith

/-- every row of the coupling matrix is −Δ, so the matrix acts on `v` as −Δ times the sum -/
theorem six_valleys (D : ℝ) (v : Fin 6 → ℝ) :
    ((∀ i, v i = 1) → ∑ j, (-D) * v j = -6 * D) ∧ ((∑ j, v j = 0) → ∑ j, (-D) * v j = 0) := by
  constructor
  · intro h
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · intro h
    rw [← Finset.mul_sum, h, mul_zero]

theorem ionisation_quadratic (n Nd n1 : ℝ) (h : Nd - n ≠ 0) (e : n * n / (Nd - n) = n1) :
    n ^ 2 + n1 * n - n1 * Nd = 0 := by
  rw [div_eq_iff h] at e
  linear_combination e

/-- in units of 10¹⁴ per cm³: n₁ = 0.243, N_d = 100 -/
theorem freeze_out (n : ℝ) (hn : 0 < n) (h : n ^ 2 + 0.243 * n - 0.243 * 100 = 0) : (4.8 : ℝ) < n ∧ n < (4.85 : ℝ) := by
  constructor
  · by_contra hc
    push_neg at hc
    nlinarith
  · by_contra hc
    push_neg at hc
    nlinarith

/-- in units of 10¹⁶ per cm³: n₁ = 241, N_d = 1 -/
theorem room (n : ℝ) (hn : 0 < n) (h : n ^ 2 + 241 * n - 241 * 1 = 0) : (0.995 : ℝ) < n ∧ n < (0.997 : ℝ) := by
  constructor
  · by_contra hc
    push_neg at hc
    nlinarith
  · by_contra hc
    push_neg at hc
    nlinarith

theorem radius_P : (1.46 : ℝ) < 133.5 / (2 * 45.6) ∧ (133.5 / (2 * 45.6) : ℝ) < 1.47 := by
  constructor <;> norm_num

/-- `n = 3.5·10⁻³ nm⁻³`; the cube of 0.22 is 0.0106 and of 0.23 is 0.0122 -/
theorem mott : (0.22 : ℝ) ^ 3 < 3.5e-3 * 1.46 ^ 3 ∧ (3.5e-3 * 1.46 ^ 3 : ℝ) < 0.23 ^ 3 := by
  constructor <;> norm_num

end

end WikiPhysics.DonorImpurity
