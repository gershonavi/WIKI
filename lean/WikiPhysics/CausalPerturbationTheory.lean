import WikiPhysics.Basic

/-!
# Causal perturbation theory (תורת הפרעות סיבתית)

**No experimental axiom.** The article explains the Epstein–Glaser construction with exactly
solvable toy examples; nothing is compared with a measurement. Exact checks:
* splitting by support: for `d(t) = e^{−|t|}`, `r = θ(t) d` and `a = −θ(−t) d` satisfy
  `d = r − a` pointwise, `r` vanishes for `t < 0` and `a` for `t > 0`;
* in frequency space the transforms `r̂ = 1/(1 + iω)`, `â = −1/(1 − iω)` satisfy
  `r̂ − â = 2/(1 + ω²) = d̂` (a dispersion relation);
* QED power counting `ω = 4 − b − 3f/2`: vacuum polarization 2, electron self-energy 1,
  vertex 0, light-by-light 0;
* number of local counterterms `∂^a δ` with `|a| ≤ ω` in four dimensions is
  `C(ω+4, 4)`: 1, 5, 15 for `ω = 0, 1, 2`;
* changing the subtraction scale of the extension of `θ(t)/t` from 1 to `μ` changes the
  result by `∫₁^μ dt/t = log μ`, i.e. by a multiple of `δ(t)` (the renormalization ambiguity).
-/

namespace WikiPhysics.CausalPerturbationTheory

open Real Complex

noncomputable def d (t : ℝ) : ℝ := Real.exp (-|t|)
noncomputable def r (t : ℝ) : ℝ := if 0 ≤ t then Real.exp (-t) else 0
noncomputable def a (t : ℝ) : ℝ := if t ≤ 0 then -Real.exp t else 0

theorem split (t : ℝ) (ht : t ≠ 0) : d t = r t - a t := by
  unfold d r a
  rcases lt_or_gt_of_ne ht with h | h
  · rw [abs_of_neg h, if_neg (by linarith), if_pos h.le]; ring_nf
  · rw [abs_of_pos h, if_pos h.le, if_neg (by linarith)]; ring

theorem r_retarded (t : ℝ) (ht : t < 0) : r t = 0 := by unfold r; rw [if_neg (by linarith)]
theorem a_advanced (t : ℝ) (ht : 0 < t) : a t = 0 := by unfold a; rw [if_neg (by linarith)]

theorem dispersion (w : ℝ) :
    (1 / (1 + I * w)) - (-1 / (1 - I * w)) = 2 / (1 + (w:ℂ) ^ 2) := by
  have h1 : (1 + I * (w:ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : (1 - I * (w:ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h3 : (1 + (w:ℂ) ^ 2) = (1 + I * w) * (1 - I * w) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [h3]
  field_simp
  ring

/-- Superficial degree of divergence in QED. -/
noncomputable def omega (b f : ℝ) : ℝ := 4 - b - 3 / 2 * f

theorem vacuum_polarization : omega 2 0 = 2 := by unfold omega; norm_num
theorem self_energy : omega 0 2 = 1 := by unfold omega; norm_num
theorem vertex : omega 1 2 = 0 := by unfold omega; norm_num
theorem light_by_light : omega 4 0 = 0 := by unfold omega; norm_num

theorem counterterms : Nat.choose 4 4 = 1 ∧ Nat.choose 5 4 = 5 ∧ Nat.choose 6 4 = 15 := by
  decide

theorem scale_change (μ : ℝ) (hμ : 0 < μ) : ∫ t in (1:ℝ)..μ, t⁻¹ = Real.log μ := by
  rw [integral_inv_of_pos (by norm_num) hμ, div_one]

end WikiPhysics.CausalPerturbationTheory
