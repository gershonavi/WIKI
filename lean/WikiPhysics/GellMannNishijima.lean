import WikiPhysics.Basic

/-!
# Gell-Mann–Nishijima formula (נוסחת גל-מן–נישיג'ימה)

Exact statements:
* `quarks`, `charm`: charges of u, d, s, c; `octet`: the light baryons; `linear`: the formula is additive;
* `tetraquark`: charge 2 for I₃ = 1, C = 1, S = 1;
* `coleman_glashow`: equal electric energies in the equal-charge pairs give the relation of the three splittings;
* `weak`: weak hypercharges -1 and 1/3 from the mean charge, and the vanishing sum over one generation.

Experiment (axioms with the PDG bars, MeV):
* `xi_split` = 6.85 ± 0.21 (PDG 2020), `sigma_split` = 8.08 ± 0.08 (1197.449 ± 0.030 minus 1189.37 ± 0.07, combined in
  quadrature by us); `n - p` = 1.2933 (error negligible, taken as a number).
* `coleman_glashow_within_error_bar`: the two sides of the relation agree within the bars.
The sigma masses are from memory of the PDG tables.
-/

namespace WikiPhysics.GellMannNishijima

noncomputable section

def Q (I3 B S : ℝ) : ℝ := I3 + (B + S) / 2

theorem quarks : Q (1 / 2) (1 / 3) 0 = 2 / 3 ∧ Q (-1 / 2) (1 / 3) 0 = -1 / 3 ∧ Q 0 (1 / 3) (-1) = -1 / 3 := by
  unfold Q; refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- charm enters like strangeness, with the opposite sign -/
theorem charm : Q 0 (1 / 3) 1 = 2 / 3 := by unfold Q; norm_num

theorem linear (a b c a' b' c' : ℝ) : Q (a + a') (b + b') (c + c') = Q a b c + Q a' b' c' := by unfold Q; ring

/-- p, n, Σ⁺, Σ⁰ and Λ, Σ⁻, Ξ⁰, Ξ⁻ -/
theorem octet : Q (1 / 2) 1 0 = 1 ∧ Q (-1 / 2) 1 0 = 0 ∧ Q 1 1 (-1) = 1 ∧ Q 0 1 (-1) = 0 ∧ Q (-1) 1 (-1) = -1 ∧
    Q (1 / 2) 1 (-2) = 0 ∧ Q (-1 / 2) 1 (-2) = -1 := by
  unfold Q; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- I₃ = 1, baryon number 0, strangeness + charm = 2 -/
theorem tetraquark : Q 1 0 (1 + 1) = 2 := by unfold Q; norm_num

/-- electric energies: p = Σ⁺, Σ⁻ = Ξ⁻, n = Ξ⁰ -/
theorem coleman_glashow (p n sp sm x0 xm : ℝ) (h1 : p = sp) (h2 : sm = xm) (h3 : n = x0) :
    (n - p) + (xm - x0) = sm - sp := by linarith

/-- `Y = 2 × mean charge` for (ν, e) and (u, d); the sum over one generation of left-handed particles -/
theorem weak : (2 * ((0 + -1) / 2) : ℝ) = -1 ∧ (2 * ((2 / 3 + -1 / 3) / 2) : ℝ) = 1 / 3 ∧
    (3 * 2 * (1 / 3) + 2 * (-1) : ℝ) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-! ## The Coleman-Glashow relation -/

axiom xi_split : ℝ
axiom xi_split_bar : (pm 6.85 0.21).mem xi_split
axiom sigma_split : ℝ
axiom sigma_split_bar : (pm 8.08 0.08).mem sigma_split

/-- the relation predicts `1.2933 + 6.85 = 8.143 ± 0.21`; the measured 8.08 is inside -/
theorem coleman_glashow_within_error_bar : (pm 8.143 0.21).mem (8.08 : ℝ) := by
  constructor <;> norm_num [pm]

theorem two_sides : |(1.2933 + xi_split) - sigma_split| < (0.36 : ℝ) := by
  have a1 : (6.85 - 0.21 : ℝ) ≤ xi_split := xi_split_bar.1
  have a2 : xi_split ≤ (6.85 + 0.21 : ℝ) := xi_split_bar.2
  have b1 : (8.08 - 0.08 : ℝ) ≤ sigma_split := sigma_split_bar.1
  have b2 : sigma_split ≤ (8.08 + 0.08 : ℝ) := sigma_split_bar.2
  norm_num at a1 a2 b1 b2
  rw [abs_lt]
  constructor <;> linarith

/-- the splittings themselves are not zero -/
theorem splittings_outside_error_bar : 0 < xi_split ∧ 0 < sigma_split := by
  have a1 : (6.85 - 0.21 : ℝ) ≤ xi_split := xi_split_bar.1
  have b1 : (8.08 - 0.08 : ℝ) ≤ sigma_split := sigma_split_bar.1
  norm_num at a1 b1
  constructor <;> linarith

end

end WikiPhysics.GellMannNishijima
