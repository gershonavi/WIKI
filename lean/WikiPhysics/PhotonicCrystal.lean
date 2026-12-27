import Mathlib

/-!
# Photonic crystal — גביש פוטוני

* `rho_gt_one`: ½(n₁/n₂ + n₂/n₁) − 1 = (n₁−n₂)²/(2n₁n₂), so it exceeds 1 whenever n₁ ≠ n₂.
* `gap_edge`: for the quarter-wave stack, cos²φ − ρ sin²φ = −1 iff cos²φ = ((n₂−n₁)/(n₁+n₂))².
* `gap_centre`: at φ = π/2 the right-hand side is −ρ, inside the gap.
* `mirror_example`: (n₂−n₁)/(n₂+n₁) = 17/75 for 1.45 and 2.3; layer thicknesses 94.8 and 59.8 nm.
* `reflectance`: for N = 5 and N = 10 pairs on glass (1.5) R is in (0.973, 0.975) and (0.9997, 0.9998).
* `opal`: 2d√(n² − sin²θ) with D = 250 nm is between 549 and 551 nm at 0° and between 467 and 469 nm at 45°.
Not derived here: the Bloch relation of the two-layer stack, and the admittance rule n²/Y.
No experimental axiom: refractive indices are rounded design values.
-/

namespace WikiPhysics.PhotonicCrystal

noncomputable section

open Real

def rho (n1 n2 : ℝ) : ℝ := (n1 / n2 + n2 / n1) / 2

theorem rho_sub_one (n1 n2 : ℝ) (h1 : 0 < n1) (h2 : 0 < n2) :
    rho n1 n2 - 1 = (n1 - n2) ^ 2 / (2 * n1 * n2) := by
  unfold rho
  have := h1.ne'
  have := h2.ne'
  rw [div_add_div _ _ h2.ne' h1.ne', div_div, div_sub_one (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem rho_gt_one (n1 n2 : ℝ) (h1 : 0 < n1) (h2 : 0 < n2) (h : n1 ≠ n2) : 1 < rho n1 n2 := by
  have e := rho_sub_one n1 n2 h1 h2
  have p : 0 < (n1 - n2) ^ 2 / (2 * n1 * n2) := by
    have : n1 - n2 ≠ 0 := sub_ne_zero.mpr h
    positivity
  linarith

theorem gap_edge (n1 n2 p : ℝ) (h1 : 0 < n1) (h2 : 0 < n2) :
    Real.cos p ^ 2 - rho n1 n2 * Real.sin p ^ 2 = -1 ↔
      Real.cos p ^ 2 = ((n2 - n1) / (n1 + n2)) ^ 2 := by
  have hs : Real.sin p ^ 2 = 1 - Real.cos p ^ 2 := by
    have := Real.sin_sq_add_cos_sq p; linarith
  have hr : rho n1 n2 = (n1 ^ 2 + n2 ^ 2) / (2 * n1 * n2) := by
    have e := rho_sub_one n1 n2 h1 h2
    have : rho n1 n2 = 1 + (n1 - n2) ^ 2 / (2 * n1 * n2) := by linarith
    rw [this, eq_div_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    ring
  have hd : (0 : ℝ) < 2 * n1 * n2 := by positivity
  have ht : (0 : ℝ) < (n1 + n2) ^ 2 := by positivity
  rw [hs, hr, div_pow, eq_div_iff ht.ne']
  have key : (Real.cos p ^ 2 - (n1 ^ 2 + n2 ^ 2) / (2 * n1 * n2) * (1 - Real.cos p ^ 2) + 1) * (2 * n1 * n2)
      = Real.cos p ^ 2 * (n1 + n2) ^ 2 - (n2 - n1) ^ 2 := by
    have c : (n1 ^ 2 + n2 ^ 2) / (2 * n1 * n2) * (2 * n1 * n2) = n1 ^ 2 + n2 ^ 2 :=
      div_mul_cancel₀ _ hd.ne'
    linear_combination (Real.cos p ^ 2 - 1) * c
  constructor
  · intro h
    have z : Real.cos p ^ 2 - (n1 ^ 2 + n2 ^ 2) / (2 * n1 * n2) * (1 - Real.cos p ^ 2) + 1 = 0 := by
      linarith
    rw [z] at key; linarith
  · intro h
    have z : (Real.cos p ^ 2 - (n1 ^ 2 + n2 ^ 2) / (2 * n1 * n2) * (1 - Real.cos p ^ 2) + 1)
        * (2 * n1 * n2) = 0 := by linarith
    have := (mul_eq_zero.mp z).resolve_right hd.ne'
    linarith

theorem gap_centre (n1 n2 : ℝ) :
    Real.cos (π / 2) ^ 2 - rho n1 n2 * Real.sin (π / 2) ^ 2 = -rho n1 n2 := by
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

theorem mirror_example :
    ((2.3 : ℝ) - 1.45) / (2.3 + 1.45) = 17 / 75 ∧ (94.8 : ℝ) < 550 / (4 * 1.45) ∧
      550 / (4 * 1.45) < (94.9 : ℝ) ∧ (59.7 : ℝ) < 550 / (4 * 2.3) ∧ 550 / (4 * 2.3) < (59.8 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

def refl (N : ℕ) : ℝ :=
  ((1.5 * (2.3 / 1.45) ^ (2 * N) - 1) / (1.5 * (2.3 / 1.45) ^ (2 * N) + 1)) ^ 2

theorem reflectance :
    0.973 < refl 5 ∧ refl 5 < 0.975 ∧ 0.9997 < refl 10 ∧ refl 10 < 0.9998 := by
  unfold refl
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem opal :
    (549 : ℝ) < Real.sqrt (4 * (2 / 3 * 250 ^ 2) * (0.74 * 1.45 ^ 2 + 0.26)) ∧
      Real.sqrt (4 * (2 / 3 * 250 ^ 2) * (0.74 * 1.45 ^ 2 + 0.26)) < 551 ∧
      (467 : ℝ) < Real.sqrt (4 * (2 / 3 * 250 ^ 2) * (0.74 * 1.45 ^ 2 + 0.26 - 1 / 2)) ∧
      Real.sqrt (4 * (2 / 3 * 250 ^ 2) * (0.74 * 1.45 ^ 2 + 0.26 - 1 / 2)) < 469 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end

end WikiPhysics.PhotonicCrystal
