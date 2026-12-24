import WikiPhysics.Basic

/-!
# Asymptotic freedom — one-loop running of the strong coupling

* Experimental axiom: α_s(M_Z) = 0.1180 ± 0.0009 (PDG world average).
* Theory (one loop, n_f = 5): dα/d ln Q = −(b₀/2π) α², b₀ = 11 − 2n_f/3 = 23/3, hence
  1/α(Q) = 1/α(M_Z) + (b₀/2π) ln(Q/M_Z). At Q = e·M_Z ≈ 248 GeV (ln = 1 exactly):
  1/α(Q) = 1/α(M_Z) + 23/(6π).
* Propagated: 1/α(Q) ∈ [9.62, 9.79], so α_s(248 GeV) ∈ [0.102, 0.104]. This propagates the
  bar through one-loop running only; two-loop terms and thresholds are not included.
* Comparisons (weak — there is no measurement at 248 GeV among the axioms): the propagated
  one-loop value is not the non-running value 0.118, and the QED-like (screening) sign of the
  beta function gives a different inverse coupling. These only show that the running is
  resolvable given the bar at M_Z; they do not test QCD against data at 248 GeV.
* Algebra: b₀ > 0 ⇔ n_f < 33/2 for SU(3); the general one-loop coefficient 11N/3 − 2n_f/3.
-/

namespace WikiPhysics.AsymptoticFreedom

def alphaMZ : Bar := ⟨0.1180 - 0.0009, 0.1180 + 0.0009⟩

axiom αs : ℝ
axiom αs_measured : alphaMZ.mem αs

theorem t_bounds : (1.2201 : ℝ) < 23 / (6 * Real.pi) ∧ 23 / (6 * Real.pi) < 1.2203 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 6 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem inv_within (a : ℝ) (ha : alphaMZ.mem a) :
    (9.62 : ℝ) ≤ 1 / a + 23 / (6 * Real.pi) ∧ 1 / a + 23 / (6 * Real.pi) ≤ 9.79 := by
  obtain ⟨h1, h2⟩ := ha
  have h1' : (0.1180 - 0.0009 : ℝ) ≤ a := h1
  have h2' : a ≤ (0.1180 + 0.0009 : ℝ) := h2
  have hpos : (0 : ℝ) < a := by linarith
  have i1 : (1 / (0.1180 + 0.0009) : ℝ) ≤ 1 / a := one_div_le_one_div_of_le hpos h2'
  have i2 : 1 / a ≤ (1 / (0.1180 - 0.0009) : ℝ) := one_div_le_one_div_of_le (by norm_num) h1'
  have ht := t_bounds
  norm_num at i1 i2
  rw [one_div]
  constructor <;> linarith [ht.1, ht.2]

theorem alpha_within (a : ℝ) (ha : alphaMZ.mem a) :
    (0.102 : ℝ) ≤ 1 / (1 / a + 23 / (6 * Real.pi)) ∧
      1 / (1 / a + 23 / (6 * Real.pi)) ≤ 0.104 := by
  obtain ⟨l, u⟩ := inv_within a ha
  have hx : (0 : ℝ) < 1 / a + 23 / (6 * Real.pi) := by linarith
  constructor
  · rw [le_div_iff₀ hx]; nlinarith
  · rw [div_le_iff₀ hx]; nlinarith

theorem no_running_excluded (a : ℝ) (ha : alphaMZ.mem a) :
    1 / (1 / a + 23 / (6 * Real.pi)) ≠ 0.118 := by
  intro h; have := (alpha_within a ha).2; rw [h] at this; norm_num at this

theorem screening_sign_excluded (a : ℝ) (ha : alphaMZ.mem a) :
    1 / a - 23 / (6 * Real.pi) ≠ 1 / a + 23 / (6 * Real.pi) := by
  have := t_bounds.1
  intro h; linarith

theorem free_iff (nf : ℝ) : 0 < 11 - 2 * nf / 3 ↔ nf < 33 / 2 := by
  constructor <;> intro h <;> linarith

theorem general_coefficient (N nf : ℝ) (h3 : N = 3) : 11 * N / 3 - 2 * nf / 3 = 11 - 2 * nf / 3 := by
  subst h3; ring

end WikiPhysics.AsymptoticFreedom
