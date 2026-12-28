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
* `vortex_balance`: E − TS = (πρ − 2kT) ln(L/a) vanishes at ρ = (2/π) kT; `exponent_quarter`: kT/(2πρ) = 1/4 there. `magnon_primitive`: ln(1 − e^{−x}) is an antiderivative of 1/(eˣ − 1).
* `complete_square`: the identity behind ⟨cos θ⟩ = e^{−s²/2}.
* `graphene_displacement`: elastic constants 9.9 and 22.2 eV/Å² (rounded, from memory) and ln(L/a) = 17.5 give 0.10 Å.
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

theorem vortex_balance (kT l : ℝ) : (Real.pi * (2 / Real.pi * kT) - 2 * kT) * l = 0 := by
  have h := Real.pi_ne_zero
  have e : Real.pi * (2 / Real.pi * kT) = 2 * kT := by
    rw [← mul_assoc, mul_div_cancel₀ _ h]
  rw [e, sub_self, zero_mul]

theorem exponent_quarter (kT : ℝ) (hk : kT ≠ 0) : kT / (2 * Real.pi * (2 / Real.pi * kT)) = 1 / 4 := by
  have h := Real.pi_ne_zero
  have e : 2 * Real.pi * (2 / Real.pi * kT) = 4 * kT := by
    have : Real.pi * (2 / Real.pi) = 2 := by rw [mul_div_cancel₀ _ h]
    calc 2 * Real.pi * (2 / Real.pi * kT) = 2 * (Real.pi * (2 / Real.pi)) * kT := by ring
      _ = 4 * kT := by rw [this]; ring
  rw [e, div_eq_div_iff (mul_ne_zero (by norm_num) hk) (by norm_num)]
  ring

theorem magnon_primitive (x : ℝ) (hx : 0 < x) : HasDerivAt (fun s => Real.log (1 - Real.exp (-s))) (1 / (Real.exp x - 1)) x := by
  have h0 : Real.exp (-x) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h1 : HasDerivAt (fun s : ℝ => -s) (-1) x := hasDerivAt_neg x
  have h2 := (h1.exp.const_sub 1).log (by linarith)
  convert h2 using 1
  have h3 : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h4 : Real.exp x - 1 ≠ 0 := by
    have : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
    linarith
  have h5 : 1 - Real.exp (-x) ≠ 0 := by linarith
  rw [div_eq_div_iff h4 h5, Real.exp_neg]
  field_simp
  try ring

theorem complete_square (t s : ℂ) (hs : s ≠ 0) :
    Complex.I * t - t ^ 2 / (2 * s ^ 2) = -((t - Complex.I * s ^ 2) ^ 2 / (2 * s ^ 2)) - s ^ 2 / 2 := by
  have h : Complex.I ^ 2 = -1 := Complex.I_sq
  have e : (t - Complex.I * s ^ 2) ^ 2 = t ^ 2 - 2 * Complex.I * t * s ^ 2 - s ^ 4 := by linear_combination s ^ 4 * h
  rw [e]
  field_simp
  ring

theorem graphene_displacement : (0.099 : ℝ) ^ 2 < 0.02585 / (2 * 3.14159) * (1 / 9.9 + 1 / 22.2) * 17.5 ∧
    0.02585 / (2 * 3.14159) * (1 / 9.9 + 1 / 22.2) * 17.5 < (0.105 : ℝ) ^ 2 := by constructor <;> norm_num

end

end WikiPhysics.MerminWagner
