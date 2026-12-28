import WikiPhysics.Basic

/-!
# Gauge group (חבורת כיול)

**Experimental axioms:** the QCD colour factors combined from e⁺e⁻ data (S. Kluth, review hep-ex/0603011, 2006):
`C_A = 2.89 ± 0.21`, `C_F = 1.30 ± 0.09` (published errors).
* `su3_within_error_bar`: the group SU(3), with `C_A = 3` and `C_F = 4/3`, lies inside both bars;
* `su2_excluded`, `su4_excluded`, `so3_excluded`, `abelian_excluded`: other groups lie outside.
The formulas `C_A = N`, `C_F = (N²−1)/(2N)` are the standard ones; the article derives `C_F` from a trace.
For SO(3) with a triplet the same normalization (index 1/2) gives `C_A = C_F = 1/2`.

Exact checks:
* `plaquette_invariant`, `trivial_flux_is_pure_gauge`: Z₂ gauge theory on one square, by exhaustion: a gauge
  transformation never changes the flux, and every configuration with zero flux is a pure gauge;
* `wilson_loop_invariant`: `tr (g U g⁻¹) = tr U`;
* `phase_covariant`: the covariant derivative of a phase-rotated wave rotates by the same phase (algebraic part);
* `sm_dimension`, `sm_anomaly`: 12 generators, and the sums of hypercharge and its cube over one family vanish.

Not checked: the infinite-dimensional group of gauge transformations, homotopy groups and the figure.
-/

namespace WikiPhysics.GaugeGroupBasics

open WikiPhysics

noncomputable section

axiom CA : ℝ
axiom CF : ℝ
axiom CA_measured : (pm 2.89 0.21).mem CA
axiom CF_measured : (pm 1.30 0.09).mem CF

def suCA (N : ℝ) : ℝ := N
def suCF (N : ℝ) : ℝ := (N ^ 2 - 1) / (2 * N)

lemma CA_lo : (2.68 : ℝ) ≤ CA := by
  have h : (2.89 : ℝ) - 0.21 ≤ CA := CA_measured.1
  linarith
lemma CA_hi : CA ≤ (3.10 : ℝ) := by
  have h : CA ≤ (2.89 : ℝ) + 0.21 := CA_measured.2
  linarith

theorem su3_within_error_bar : (pm 2.89 0.21).mem (suCA 3) ∧ (pm 1.30 0.09).mem (suCF 3) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show (2.89 : ℝ) - 0.21 ≤ suCA 3
    unfold suCA; norm_num
  · show suCA 3 ≤ (2.89 : ℝ) + 0.21
    unfold suCA; norm_num
  · show (1.30 : ℝ) - 0.09 ≤ suCF 3
    unfold suCF; norm_num
  · show suCF 3 ≤ (1.30 : ℝ) + 0.09
    unfold suCF; norm_num

theorem su2_excluded : suCA 2 < CA := by
  have := CA_lo
  unfold suCA; linarith

theorem su4_excluded : CA < suCA 4 := by
  have := CA_hi
  unfold suCA; linarith

theorem so3_excluded : (1 / 2 : ℝ) < CA := by
  have := CA_lo
  linarith

theorem abelian_excluded : (0 : ℝ) < CA := by
  have := CA_lo
  linarith

/-- trace argument: `N · C_F = (N² − 1)/2` -/
theorem casimir_from_trace (N C : ℝ) (hN : N ≠ 0) (h : N * C = (N ^ 2 - 1) / 2) : C = suCF N := by
  unfold suCF
  rw [eq_div_iff (mul_ne_zero two_ne_zero hN)]
  linarith

theorem plaquette_invariant : ∀ u1 u2 u3 u4 s1 s2 s3 s4 : Bool,
    xor (xor (xor (xor s1 s2) u1) (xor (xor s2 s3) u2)) (xor (xor (xor s3 s4) u3) (xor (xor s4 s1) u4))
      = xor (xor u1 u2) (xor u3 u4) := by
  intro u1 u2 u3 u4 s1 s2 s3 s4
  cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> rfl

theorem trivial_flux_is_pure_gauge : ∀ u1 u2 u3 u4 : Bool, xor (xor u1 u2) (xor u3 u4) = false →
    ∃ s1 s2 s3 s4 : Bool, u1 = xor s1 s2 ∧ u2 = xor s2 s3 ∧ u3 = xor s3 s4 ∧ u4 = xor s4 s1 := by
  intro u1 u2 u3 u4 h
  refine ⟨false, u1, xor u1 u2, u4, ?_, ?_, ?_, ?_⟩ <;>
    cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> simp_all

/-- 2⁴ configurations, orbits of size 2⁴/2, hence two orbits -/
theorem orbit_count : 2 ^ 4 / (2 ^ 4 / 2) = 2 ∧ 2 ^ (12 - 9 + 1) = 2 ^ 4 := by norm_num

theorem wilson_loop_invariant (g gi U : Matrix (Fin 2) (Fin 2) ℂ) (h : gi * g = 1) :
    Matrix.trace (g * U * gi) = Matrix.trace U := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- `ψ' = uψ`, `∂ψ' = u(∂ψ + iα'ψ)`, `A' = A + α'/q`: then `∂ψ' − iqA'ψ' = u(∂ψ − iqAψ)` -/
theorem phase_covariant (u ψ dψ A dα q : ℂ) (hq : q ≠ 0) :
    u * (dψ + Complex.I * dα * ψ) - Complex.I * q * (A + dα / q) * (u * ψ)
      = u * (dψ - Complex.I * q * A * ψ) := by
  field_simp
  ring

theorem sm_dimension : 1 + (2 ^ 2 - 1) + (3 ^ 2 - 1) = 12 ∧ 5 ^ 2 - 1 = 24 ∧ 10 * 9 / 2 = 45 := by norm_num

/-- one family of left-handed fields: Q, u-bar, d-bar, L, e-bar -/
theorem sm_anomaly :
    6 * (1 / 6 : ℚ) + 3 * (-2 / 3) + 3 * (1 / 3) + 2 * (-1 / 2) + 1 = 0 ∧
    6 * (1 / 6 : ℚ) ^ 3 + 3 * (-2 / 3) ^ 3 + 3 * (1 / 3) ^ 3 + 2 * (-1 / 2) ^ 3 + 1 ^ 3 = 0 := by
  constructor <;> norm_num

end

end WikiPhysics.GaugeGroupBasics
