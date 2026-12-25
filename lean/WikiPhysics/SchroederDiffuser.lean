import WikiPhysics.Basic

/-!
# Schroeder diffuser (מפזר שרדר)

**No experimental axiom.** The file checks the number theory and the design arithmetic:
* the quadratic-residue sequences `sₙ = n² mod N` for `N = 7` and `N = 11`, and their
  symmetry `s_{N−n} = s_n` (because `(N − n)² ≡ n² (mod N)`);
* well depths `dₙ = sₙ λ₀/(2N)`: for `f₀ = 500 Hz` (`λ₀ = 0.686 m`) and `N = 7` the unit
  depth is `0.049 m` and the deepest well (`s = 4`) is `0.196 m`;
* the upper frequency limit `c/(2w)` for well width `w = 5 cm`: `3430 Hz`.
(The flatness of the reflection spectrum, `|Σ e^{2πi sₙ k/N}|² = N`, was checked
numerically for N = 7, 11, 13.)
-/

namespace WikiPhysics.SchroederDiffuser

def qrd (N : ℕ) : List ℕ := (List.range N).map (fun n => n ^ 2 % N)

theorem qrd7 : qrd 7 = [0, 1, 4, 2, 2, 4, 1] := by decide
theorem qrd11 : qrd 11 = [0, 1, 4, 9, 5, 3, 3, 5, 9, 4, 1] := by decide

theorem symmetric (N n : ℕ) (h : n ≤ N) : (N - n) ^ 2 % N = n ^ 2 % N := by
  have : ((N - n : ℕ) : ℤ) = (N : ℤ) - n := by push_cast [Nat.cast_sub h]; ring
  apply Int.ofNat.inj
  push_cast
  rw [this]
  have e : ((N : ℤ) - n) ^ 2 = n ^ 2 + N * (N - 2 * n) := by ring
  rw [e, Int.add_mul_emod_self_left]

theorem depths : (343:ℝ) / 500 / (2 * 7) = 0.049 ∧ 4 * ((343:ℝ) / 500 / (2 * 7)) = 0.196 := by
  constructor <;> norm_num

theorem upper_limit : (343:ℝ) / (2 * 0.05) = 3430 := by norm_num

end WikiPhysics.SchroederDiffuser
