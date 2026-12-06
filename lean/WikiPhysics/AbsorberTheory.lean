import WikiPhysics.Basic

/-!
# Wheeler–Feynman absorber theory — Partridge's antenna test

* Experimental axiom: fractional difference between microwave power radiated into the open sky and into a
  local absorber, δ = (−1.1 ± 1.6) × 10⁻⁹ (Partridge, Nature 244, 263 (1973), as reported by Raju,
  arXiv:0808.0767).
* Theory: with complete absorption in the future the absorber theory reproduces retarded radiation: δ = 0.
* Excluded: a future-transparent universe (δ = 1) and any transparency of 10⁻⁸.
* Worked numbers: τ₀ = (2/3) r_e/c, the classical lifetime of a 589 nm oscillator.
-/

namespace WikiPhysics.AbsorberTheory

axiom delta : ℝ
axiom delta_measured : (pm (-1.1e-9) 1.6e-9).mem delta

theorem full_absorption_within_error_bar : (pm (-1.1e-9) 1.6e-9).mem 0 := by
  constructor <;> norm_num

theorem transparent_future_excluded : ¬ (pm (-1.1e-9) 1.6e-9).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem small_transparency_excluded : ¬ (pm (-1.1e-9) 1.6e-9).mem 1e-8 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

noncomputable def tau0 : ℝ := 2 / 3 * 2.8179403262e-15 / c

theorem tau0_value : 6.266e-24 < tau0 ∧ tau0 < 6.267e-24 := by
  unfold tau0 c; constructor <;> norm_num

/-- Classical damping rate γ = ω² τ₀ at 589 nm gives a lifetime 1/γ between 15.5 and 15.7 ns. -/
theorem classical_lifetime :
    15.5e-9 < 1 / ((2 * Real.pi * c / 589e-9) ^ 2 * tau0) ∧ 1 / ((2 * Real.pi * c / 589e-9) ^ 2 * tau0) < 15.7e-9 := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  obtain ⟨t1, t2⟩ := tau0_value
  have hc : c = 299792458 := rfl
  have hpos : 0 < (2 * Real.pi * c / 589e-9) ^ 2 * tau0 := by
    apply mul_pos; · positivity
    · linarith
  have key : (2 * Real.pi * c / 589e-9) ^ 2 * tau0 = Real.pi ^ 2 * (4 * c ^ 2 / 589e-9 ^ 2) * tau0 := by ring
  rw [hc] at key
  constructor
  · rw [lt_div_iff₀ hpos, key]; nlinarith [mul_pos (mul_pos Real.pi_pos Real.pi_pos) (show (0:ℝ) < 4 * 299792458 ^ 2 / 589e-9 ^ 2 by norm_num)]
  · rw [div_lt_iff₀ hpos, key]; nlinarith [mul_pos (mul_pos Real.pi_pos Real.pi_pos) (show (0:ℝ) < 4 * 299792458 ^ 2 / 589e-9 ^ 2 by norm_num)]

end WikiPhysics.AbsorberTheory
