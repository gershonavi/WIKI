import WikiPhysics.Basic

/-!
# Mermin–Wagner theorem (משפט מרמין–וגנר)

**Experimental axiom** (10⁻⁹ g cm⁻² K⁻¹): slope of the superfluid jump against transition temperature in helium films, `≈ 3.5`
(Bishop and Reppy, 1978, as quoted in lecture notes of the University of Illinois). No error is given there; the bar `± 0.2` is
**ours**.
* `jump_within_error_bar`: the universal value `2 m² k_B/(π ħ²) = 3.49` lies inside; `naive_excluded`: without the factor
  `2/π` (stiffness equal to `k_B T`) the value lies outside.

Derivations: `twist_energy` (scaling `L^{d−2}` for d = 1, 2, 3), `mode_sum_2d` (the mode integral is a logarithm),
`fluctuations_unbounded` (it exceeds every bound), `fluctuations_unbounded_1d`, `walk` (variance of the chain).

Not checked: the theorem itself (Bogoliubov's inequality for the spin model), the Gaussian average of the cosine, the
numbers with logarithms in the article, the vortex transition.
-/

namespace WikiPhysics.MerminWagner

open WikiPhysics

noncomputable section

axiom slope : ℝ
axiom slope_measured : (pm 3.5 0.2).mem slope

/-- `2 m² k/(π ħ²)` in 10⁻⁹ g cm⁻² K⁻¹; the numerical prefactor is `m² k/ħ²` in kg m⁻² K⁻¹ times 0.1 · 10⁹ -/
def jump : ℝ := 2 / Real.pi * ((6.6464731e-27) ^ 2 * 1.380649e-23 / (1.0545718e-34) ^ 2 * 1e8)

lemma pref : (5.484 : ℝ) < (6.6464731e-27) ^ 2 * 1.380649e-23 / (1.0545718e-34) ^ 2 * 1e8 ∧
    (6.6464731e-27) ^ 2 * 1.380649e-23 / (1.0545718e-34) ^ 2 * 1e8 < (5.485 : ℝ) := by
  constructor <;> norm_num

lemma two_over_pi : (0.6366 : ℝ) < 2 / Real.pi ∧ 2 / Real.pi < (0.6367 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ p0]; linarith
  · rw [div_lt_iff₀ p0]; linarith

lemma jump_val : (3.49 : ℝ) < jump ∧ jump < (3.50 : ℝ) := by
  obtain ⟨a, b⟩ := pref
  obtain ⟨c, d⟩ := two_over_pi
  unfold jump
  constructor <;> nlinarith

theorem jump_within_error_bar : (pm 3.5 0.2).mem jump := by
  obtain ⟨a, b⟩ := jump_val
  constructor
  · show (3.5 : ℝ) - 0.2 ≤ jump
    linarith
  · show jump ≤ (3.5 : ℝ) + 0.2
    linarith

theorem naive_excluded : slope < (6.6464731e-27) ^ 2 * 1.380649e-23 / (1.0545718e-34) ^ 2 * 1e8 := by
  have h : slope ≤ (3.5 : ℝ) + 0.2 := slope_measured.2
  have h2 := pref.1
  linarith

/-- energy of a uniform half-turn over a sample of size `L` -/
theorem twist_energy (r p L : ℝ) (hL : L ≠ 0) :
    r / 2 * (p / L) ^ 2 * L ^ 1 = r / 2 * p ^ 2 / L ∧ r / 2 * (p / L) ^ 2 * L ^ 2 = r / 2 * p ^ 2 ∧
    r / 2 * (p / L) ^ 2 * L ^ 3 = r / 2 * p ^ 2 * L := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- two dimensions: `∫ dq/q` from `1/L` to `1/a` is `log (L/a)` -/
theorem mode_sum_2d (a L : ℝ) (ha : 0 < a) (hL : 0 < L) :
    ∫ q in (1 / L)..(1 / a), 1 / q = Real.log (L / a) := by
  rw [integral_one_div_of_pos (by positivity) (by positivity)]
  congr 1
  field_simp

/-- mean square angle in two dimensions, `g = k_B T/ρ` -/
def fluct (g a L : ℝ) : ℝ := g / (2 * Real.pi) * Real.log (L / a)

theorem fluctuations_unbounded (g a B : ℝ) (hg : 0 < g) (ha : 0 < a) : ∃ L, 0 < L ∧ B < fluct g a L := by
  have hp := Real.pi_pos
  refine ⟨a * Real.exp ((B + 1) * (2 * Real.pi) / g), by positivity, ?_⟩
  unfold fluct
  rw [mul_div_cancel_left₀ _ ha.ne', Real.log_exp]
  have h : g / (2 * Real.pi) * ((B + 1) * (2 * Real.pi) / g) = B + 1 := by
    field_simp
  rw [h]; linarith

theorem fluctuations_unbounded_1d (g B : ℝ) (hg : 0 < g) : ∃ L : ℝ, B < g * L := by
  refine ⟨(B + 1) / g, ?_⟩
  rw [mul_div_cancel₀ _ hg.ne']; linarith

/-- 100 independent steps of variance 0.1 -/
theorem walk : (100 : ℝ) * 0.1 = 10 := by norm_num

end

end WikiPhysics.MerminWagner
