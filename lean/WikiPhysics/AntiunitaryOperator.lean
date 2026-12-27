import Mathlib

/-!
# Antiunitary operator — אופרטור אנטי-אוניטרי

Everything is done on ℂ² with the inner product ⟨x,y⟩ = x̄₁y₁ + x̄₂y₂.

* `K_antiunitary`, `T_antiunitary`: ⟨Ax,Ay⟩ = ⟨y,x⟩ for A = K and for spin-½ time reversal
  T(a,b) = (−b̄, ā).
* `T_antilinear`: T(c·x) = c̄·T(x).
* `T_sq`: T² = −1, and `T_phase_sq`: a phase factor does not change T².
* `kramers_orthogonal`: ⟨x,Tx⟩ = 0; `kramers_abstract`: the same from the abstract axioms.
* `wigner_sq`: the square of Wigner's 2-dimensional block, with u·ū = 1.
* `example_state`: the worked state (0.6, 0.8i).
* `spin_three_half_levels`, `spin_three_half_numbers`: characteristic polynomial and numbers of the
  spin-3/2 block with D = 1, E = 1/3.

No experimental axiom: the article contains no measured value.
Wigner's theorem and the general normal form are not proved here.
-/

namespace WikiPhysics.AntiunitaryOperator

noncomputable section

open Complex ComplexConjugate

def ip (x y : ℂ × ℂ) : ℂ := conj x.1 * y.1 + conj x.2 * y.2
def K (x : ℂ × ℂ) : ℂ × ℂ := (conj x.1, conj x.2)
def T (x : ℂ × ℂ) : ℂ × ℂ := (-conj x.2, conj x.1)

theorem K_antiunitary (x y : ℂ × ℂ) : ip (K x) (K y) = ip y x := by
  simp only [ip, K, Complex.conj_conj]; ring

theorem T_antiunitary (x y : ℂ × ℂ) : ip (T x) (T y) = ip y x := by
  simp only [ip, T, map_neg, Complex.conj_conj]; ring

theorem T_antilinear (c : ℂ) (x : ℂ × ℂ) :
    T (c * x.1, c * x.2) = (conj c * (T x).1, conj c * (T x).2) := by
  simp only [T, map_mul, Prod.mk.injEq]; constructor <;> first | trivial | ring

theorem T_sq (x : ℂ × ℂ) : T (T x) = (-x.1, -x.2) := by
  simp only [T, map_neg, Complex.conj_conj]

theorem T_phase_sq (u : ℂ) (hu : u * conj u = 1) (x : ℂ × ℂ) :
    (u * (T (u * (T x).1, u * (T x).2)).1, u * (T (u * (T x).1, u * (T x).2)).2) = (-x.1, -x.2) := by
  simp only [T, map_mul, map_neg, Complex.conj_conj, Prod.mk.injEq]
  constructor
  · linear_combination (-x.1) * hu
  · linear_combination (-x.2) * hu

theorem kramers_orthogonal (x : ℂ × ℂ) : ip x (T x) = 0 := by
  simp only [ip, T]; ring

/-- Kramers' argument from the axioms: A reverses the inner product, A² = −1, and the form is odd
in its first argument. -/
theorem kramers_abstract {V : Type*} [Neg V] (f : V → V → ℂ) (A : V → V)
    (hA : ∀ x y, f (A x) (A y) = f y x) (h2 : ∀ x, A (A x) = -x)
    (hn : ∀ x y, f (-x) y = -f x y) (x : V) : f x (A x) = 0 := by
  have h := hA (A x) x
  rw [h2, hn] at h
  have h3 : (2 : ℂ) * f x (A x) = 0 := by linear_combination (-1 : ℂ) * h
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

def W (u : ℂ) (x : ℂ × ℂ) : ℂ × ℂ := (u * conj x.2, conj u * conj x.1)

theorem wigner_sq (u : ℂ) (x : ℂ × ℂ) :
    W u (W u x) = (u ^ 2 * x.1, (conj u) ^ 2 * x.2) := by
  simp only [W, map_mul, Complex.conj_conj, Prod.mk.injEq]; constructor <;> ring

theorem example_state :
    ip ((3 / 5 : ℂ), 4 / 5 * I) (4 / 5 * I, (3 / 5 : ℂ)) = 0 := by
  have h6 : conj (3 / 5 : ℂ) = 3 / 5 := by
    rw [map_div₀, map_ofNat, map_ofNat]
  have h8 : conj (4 / 5 : ℂ) = 4 / 5 := by
    rw [map_div₀, map_ofNat, map_ofNat]
  simp only [ip, map_mul, Complex.conj_I]
  rw [h6, h8]; ring

/-- (9D/4 − x)(D/4 − x) − 3E² vanishes exactly when (x − 5D/4)² = D² + 3E² -/
theorem spin_three_half_levels (D E x : ℝ) :
    (9 / 4 * D - x) * (1 / 4 * D - x) - 3 * E ^ 2 = 0 ↔ (x - 5 / 4 * D) ^ 2 = D ^ 2 + 3 * E ^ 2 := by
  constructor <;> intro h <;> linear_combination h

theorem spin_three_half_numbers :
    (1.1547 : ℝ) < Real.sqrt (1 + 3 * (1 / 3) ^ 2) ∧ Real.sqrt (1 + 3 * (1 / 3) ^ 2) < 1.1548 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end

end WikiPhysics.AntiunitaryOperator
