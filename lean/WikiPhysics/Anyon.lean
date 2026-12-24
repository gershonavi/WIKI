import WikiPhysics.Basic

/-!
# Anyons — exchange phases, fusion of abelian anyons, Fibonacci fusion, measured braiding phase

* Experimental axiom: Fabry–Pérot interferometry in the ν = 1/3 fractional quantum Hall state
  (Nakamura, Liang, Gardner and Manfra, Nature Physics 16, 931, 2020): braiding phase
  θ_a/2π = 0.31 (+0.04, −0.02), i.e. the interval [0.29, 0.35].
* within_error_bar: the Laughlin prediction θ_a = 2π/3 (θ_a/2π = 1/3, twice the exchange phase
  π/3) is inside. Exclusion: ordinary bosons and fermions (full braid phase 0 mod 2π) are outside.
* Theory (algebra): a double exchange e^{2iθ} is trivial only for θ ∈ πℤ (here: 2θ = 2πk ⇒ θ = πk);
  N identical abelian anyons fuse to statistics N²α: three ν = 1/3 quasiparticles (α = π/3) give
  3π ≡ π, a fermion, with charge 3·(e/3) = e; the Fibonacci fusion rule τ × τ = 1 + τ gives quantum
  dimension d with d² = 1 + d, d = (1 + √5)/2, and fusion-space dimensions 1, 1, 2, 3, 5.
-/

namespace WikiPhysics.Anyon

def nakamura2020 : Bar := ⟨0.31 - 0.02, 0.31 + 0.04⟩

axiom braidPhase : ℝ
axiom braidPhase_measured : nakamura2020.mem braidPhase

theorem within_error_bar : nakamura2020.mem (1/3) := by
  constructor <;> norm_num [nakamura2020]

theorem boson_fermion_excluded : ¬ nakamura2020.mem 0 := by
  rintro ⟨h, _⟩
  have h' : (0.31 - 0.02 : ℝ) ≤ 0 := h
  norm_num at h'

/-- e^{2iθ} = 1 requires 2θ = 2πk, i.e. θ = πk. -/
theorem double_exchange (θ k : ℝ) (h : 2 * θ = 2 * Real.pi * k) : θ = Real.pi * k := by
  linarith

/-- Fusion: N² α with N = 3, α = π/3 gives 3π (odd multiple of π: a fermion). -/
theorem three_quasiparticles : (3 : ℝ)^2 * (Real.pi / 3) = 3 * Real.pi := by ring

theorem charge_three_thirds : (3 : ℝ) * (1/3) = 1 := by norm_num

/-- Fibonacci anyons: d² = 1 + d for d = (1 + √5)/2. -/
theorem fibonacci_dimension : ((1 + Real.sqrt 5) / 2)^2 = 1 + (1 + Real.sqrt 5) / 2 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h]

theorem fusion_space_dims : Nat.fib 1 = 1 ∧ Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 ∧
    Nat.fib 5 = 5 := by decide

end WikiPhysics.Anyon
