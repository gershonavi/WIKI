import WikiPhysics.Basic

/-!
# Kramers' theorem (משפט קרמרס)

Checks of the derivations and worked numbers in the article.  The general orthogonality `⟨ψ,Tψ⟩ = 0` is proved in
`AntiunitaryOperator.lean`; here are the consequences used in the article.

Exact statements:
* `doublet_is_scalar`: a Hermitian 2×2 matrix that commutes with the spin-1/2 time reversal is a multiple of the identity,
  so no time-reversal-even perturbation splits or mixes a Kramers pair;
* `four_levels`: the general traceless time-reversal-even 4×4 matrix squares to `z² + |α|² + |β|²`: two doublets;
* `crystal_field`: for `D S_z² + E(S_x² - S_y²)` this gives `D² + 3E²`;
* `parity_of_electrons`: `T² = (-1)^N`;
* `hyperfine_H`, `hyperfine_D`: energies `A/4, -3A/4` and `A/2, -A` with degeneracies `3,1` and `4,2` (weighted sum zero);
* `band_pair`: `E₊(k) = E₋(-k)` for a spin-orbit-split parabola, equal at `k = 0`.

Experiment (one axiom):
* `ratioDH` with `ratioDH_bar`: ratio of the ground-state hyperfine frequencies of deuterium and hydrogen,
  `327.384352522/1420.405751768 = 0.230487` (values from memory). The frequencies are known to a part in 10¹¹ or so; the bar
  `±0.0005` is **ours** and covers the neglected reduced-mass and nuclear-structure corrections.
* `ratio_within_error_bar`: `(3/2)·g_D/g_p` is inside; `same_structure_outside_error_bar`: without the factor 3/2 it is not.

Not checked here: the topological classification, crystal-field spectra of real ions.
-/

namespace WikiPhysics.KramersTheorem

noncomputable section

open Complex ComplexConjugate

/-- time reversal of one spin-1/2. -/
def T (x : ℂ × ℂ) : ℂ × ℂ := (-conj x.2, conj x.1)

/-- Hermitian matrix `!![a, b; b̄, d]` acting on a pair. -/
def Hm (a d : ℝ) (b : ℂ) (x : ℂ × ℂ) : ℂ × ℂ := (a * x.1 + b * x.2, conj b * x.1 + d * x.2)

theorem doublet_is_scalar (a d : ℝ) (b : ℂ) (h : ∀ x, Hm a d b (T x) = T (Hm a d b x)) : b = 0 ∧ d = a := by
  have h1 := h (1, 0)
  simp only [Hm, T, Prod.mk.injEq, map_zero, map_one, neg_zero, mul_zero, mul_one, zero_add, add_zero,
    Complex.conj_conj, Complex.conj_ofReal] at h1
  obtain ⟨h2, h3⟩ := h1
  constructor
  · have : 2 * b = 0 := by linear_combination h2
    simpa using this
  · exact_mod_cast h3

/-- the general traceless time-reversal-even matrix on two Kramers pairs; `α'`, `β'` stand for the conjugates. -/
def H4 (z α α' β β' : ℂ) (x : ℂ × ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (z * x.1 + α * x.2.2.1 + β * x.2.2.2,
   z * x.2.1 - β' * x.2.2.1 + α' * x.2.2.2,
   α' * x.1 - β * x.2.1 - z * x.2.2.1,
   β' * x.1 + α * x.2.1 - z * x.2.2.2)

theorem four_levels (z α α' β β' : ℂ) (x : ℂ × ℂ × ℂ × ℂ) :
    H4 z α α' β β' (H4 z α α' β β' x) =
      ((z ^ 2 + α * α' + β * β') * x.1, (z ^ 2 + α * α' + β * β') * x.2.1,
       (z ^ 2 + α * α' + β * β') * x.2.2.1, (z ^ 2 + α * α' + β * β') * x.2.2.2) := by
  simp only [H4, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem crystal_field (D E l : ℝ) :
    (9 / 4 * D - l) * (1 / 4 * D - l) - 3 * E ^ 2 = (l - 5 / 4 * D) ^ 2 - (D ^ 2 + 3 * E ^ 2) := by ring

theorem parity_of_electrons (N : ℕ) : (Odd N → (-1 : ℤ) ^ N = -1) ∧ (Even N → (-1 : ℤ) ^ N = 1) :=
  ⟨fun h => h.neg_one_pow, fun h => h.neg_one_pow⟩

/-! ## Hyperfine levels -/

/-- `S·I = (F(F+1) - S(S+1) - I(I+1))/2`. -/
def SI (F S I : ℝ) : ℝ := (F * (F + 1) - S * (S + 1) - I * (I + 1)) / 2

theorem hyperfine_H : SI 1 (1 / 2) (1 / 2) = 1 / 4 ∧ SI 0 (1 / 2) (1 / 2) = -(3 / 4) ∧
    3 * SI 1 (1 / 2) (1 / 2) + 1 * SI 0 (1 / 2) (1 / 2) = 0 := by unfold SI; norm_num

theorem hyperfine_D : SI (3 / 2) (1 / 2) 1 = 1 / 2 ∧ SI (1 / 2) (1 / 2) 1 = -1 ∧
    4 * SI (3 / 2) (1 / 2) 1 + 2 * SI (1 / 2) (1 / 2) 1 = 0 := by unfold SI; norm_num

axiom ratioDH : ℝ
axiom ratioDH_bar : (pm 0.230487 0.0005).mem ratioDH

theorem measured_ratio : (0.230486 : ℝ) < 327.384352522 / 1420.405751768 ∧
    (327.384352522 / 1420.405751768 : ℝ) < (0.230488 : ℝ) := by norm_num

theorem ratio_within_error_bar : (pm 0.230487 0.0005).mem
    ((SI (3 / 2) (1 / 2) 1 - SI (1 / 2) (1 / 2) 1) / (SI 1 (1 / 2) (1 / 2) - SI 0 (1 / 2) (1 / 2))
      * (0.8574382 / 5.5856947)) := by
  constructor
  · show (0.230487 - 0.0005 : ℝ) ≤ _; unfold SI; norm_num
  · show _ ≤ (0.230487 + 0.0005 : ℝ); unfold SI; norm_num

theorem same_structure_outside_error_bar : (0.8574382 / 5.5856947 : ℝ) < ratioDH := by
  have h : (0.230487 - 0.0005 : ℝ) ≤ ratioDH := ratioDH_bar.1
  have : (0.8574382 / 5.5856947 : ℝ) < 0.16 := by norm_num
  linarith

/-! ## Bands and entropy -/

theorem band_pair (a k : ℝ) : k ^ 2 + a * k = (-k) ^ 2 - a * (-k) := by ring

/-- entropy of a doublet, `R log 2`, is 5.76 J/(mol K). -/
theorem doublet_entropy : (5.76 : ℝ) < R * Real.log 2 ∧ R * Real.log 2 < (5.77 : ℝ) := by
  have l1 := Real.log_two_gt_d9; have l2 := Real.log_two_lt_d9
  have r1 : (8.314 : ℝ) < R := by unfold R kB NA; norm_num
  have r2 : R < (8.315 : ℝ) := by unfold R kB NA; norm_num
  constructor <;> nlinarith

end

end WikiPhysics.KramersTheorem
