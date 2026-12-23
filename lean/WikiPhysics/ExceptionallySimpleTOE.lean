import WikiPhysics.Basic

/-!
# "An Exceptionally Simple Theory of Everything" (E8 theory) — counting, and the generation tension

* Experimental axiom: number of light neutrino species from the LEP Z line shape, with the
  luminosity correction of Janot and Jadach (2020): N_ν = 2.9963 ± 0.0074.
  Three generations lie inside the bar; one or two generations are excluded. Distler and
  Garibaldi (2010) proved that three chiral generations cannot be embedded in E8, so the
  measurement is in tension with the 2007 proposal. This is a consistency statement about the
  number of generations only: E8 theory makes no quantitative prediction that can be checked.
* Theory (counting): E8 has 112 + 128 = 240 roots of squared length 2 and dimension 248 = 240 + 8;
  e8 = so(16) ⊕ 128 (120 + 128); Lisi's split 28 + 28 + 64 + 64 + 64 = 248; dim su(n) = n² − 1;
  the Standard Model algebra has dimension 8 + 3 + 1 = 12 and rank 4; sin²θ_W = 3/8 at the
  unification scale in SU(5) (tree level, before running).
-/

namespace WikiPhysics.ExceptionallySimpleTOE

def janotJadach : Bar := ⟨2.9963 - 0.0074, 2.9963 + 0.0074⟩

axiom nNu : ℝ
axiom nNu_measured : janotJadach.mem nNu

theorem three_generations_within_error_bar : janotJadach.mem 3 := by
  constructor <;> norm_num [janotJadach]

theorem two_generations_excluded : ¬ janotJadach.mem 2 := by
  rintro ⟨h, _⟩
  have h' : (2.9963 - 0.0074 : ℝ) ≤ 2 := h
  norm_num at h'

theorem one_generation_excluded : ¬ janotJadach.mem 1 := by
  rintro ⟨h, _⟩
  have h' : (2.9963 - 0.0074 : ℝ) ≤ 1 := h
  norm_num at h'

theorem e8_roots : 4 * Nat.choose 8 2 + 2 ^ 8 / 2 = 240 := by decide
theorem e8_dim : 240 + 8 = 248 := by norm_num
theorem e8_so16 : 16 * 15 / 2 + 2 ^ 7 = 248 := by norm_num
theorem e8_lisi_split : 28 + 28 + 64 + 64 + 64 = 248 := by norm_num

/-- Squared lengths of the two root types: (±1,±1,0,…) and (±½,…,±½). -/
theorem root_lengths : (1:ℝ)^2 + 1^2 = 2 ∧ 8 * (1/2 : ℝ)^2 = 2 := by norm_num

theorem sm_dim : (3^2 - 1) + (2^2 - 1) + 1 = 12 := by norm_num
theorem sm_rank : 2 + 1 + 1 = 4 := by norm_num
theorem su5_dim : 5^2 - 1 = 24 := by norm_num
theorem so10_dim : 10 * 9 / 2 = 45 := by norm_num

/-- sin²θ_W at the SU(5) scale: Tr T₃² / Tr Q² over the 5̄ = (d^c ×3, e, ν). -/
theorem weinberg_su5 :
    ((1/2 : ℝ)^2 + (-1/2)^2) / (3 * (1/3 : ℝ)^2 + (-1)^2 + 0^2) = 3/8 := by norm_num

end WikiPhysics.ExceptionallySimpleTOE
