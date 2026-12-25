import WikiPhysics.Basic

/-!
# Shape-invariant potentials (פוטנציאל אינווריאנטי בצורה)

Experimental input (axiom): the H₂ vibrational fundamental, 4161.17 cm⁻¹, with
**our** ±1% bar. Theory: the Morse formula with `ω_e = 4397.04`,
`ω_e x_e = 126.243` cm⁻¹ (computed from `D_e`, `α`, `μ`, which are themselves fitted
to spectroscopy — a consistency check, not a prediction).

Checks:
* `partner_spectrum`: `A†A ψ = Eψ ⟹ (AA†)(Aψ) = E(Aψ)` (operator algebra written
  for commuting symbols — the associativity step);
* `morse_shape_invariance`: `V₊(A) − V₋(A − α) = α(2A − α)` with
  `V∓ = A² − (2A ± α)Bu + B²u²` (`u = e^{−αx}`), i.e. `V₊(A) = A² − (2A − α)Bu + B²u²`;
* `morse_telescoping`: `Σ_{k=1}^n [(A − (k−1)α)² − (A − kα)²] = A² − (A − nα)²`;
* `coulomb_R`: `(1/(l+1)² − 1/(l+2)²) = (2l + 3)/((l+1)²(l+2)²)`;
* `h2_within_error_bar`: `4397.04 − 2 · 126.243` lies in the ±1% bar.
-/

namespace WikiPhysics.ShapeInvariance

open WikiPhysics

theorem partner_spectrum (Ad A ψ E : ℝ) (h : Ad * (A * ψ) = E * ψ) :
    A * Ad * (A * ψ) = E * (A * ψ) := by
  calc A * Ad * (A * ψ) = A * (Ad * (A * ψ)) := by ring
    _ = A * (E * ψ) := by rw [h]
    _ = E * (A * ψ) := by ring

theorem morse_shape_invariance (A B α u : ℝ) :
    (A ^ 2 - (2 * A - α) * B * u + B ^ 2 * u ^ 2) -
      ((A - α) ^ 2 - (2 * (A - α) + α) * B * u + B ^ 2 * u ^ 2) = α * (2 * A - α) := by ring

theorem morse_telescoping (A α : ℝ) (n : ℕ) :
    (Finset.range n).sum (fun k => (A - k * α) ^ 2 - (A - (k + 1) * α) ^ 2) = A ^ 2 - (A - n * α) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem coulomb_R (l : ℝ) (hl : 0 ≤ l) :
    1 / (l + 1) ^ 2 - 1 / (l + 2) ^ 2 = (2 * l + 3) / ((l + 1) ^ 2 * (l + 2) ^ 2) := by
  have h1 : (l + 1) ^ 2 ≠ 0 := by positivity
  have h2 : (l + 2) ^ 2 ≠ 0 := by positivity
  field_simp; ring

def h2_bar : Bar := ⟨4161.17 * 0.99, 4161.17 * 1.01⟩
axiom nu01 : ℝ
axiom nu01_in : h2_bar.mem nu01

theorem h2_within_error_bar : h2_bar.mem (4397.04 - 2 * 126.243) := by
  constructor <;> norm_num [h2_bar]

end WikiPhysics.ShapeInvariance
