import Mathlib

/-!
# Mott insulator (מבודד מוט)

What is checked:
* `coo_odd`: CoO has 27 + 8 = 35 electrons per formula unit, an odd number, so in band theory
  (one formula unit per primitive cell) it must have a partly filled band.
* `spin_dot_singlet`, `spin_dot_triplet`: `S₁·S₂ = (S(S+1) − 3/2)/2` equals `−3/4` for `S = 0`
  and `1/4` for `S = 1`.
* `heisenberg_mapping`: with `J = 4t²/U`, `J(S₁·S₂ − 1/4)` gives `−4t²/U` in the singlet and `0`
  in the triplet, reproducing second-order superexchange.
* `superexchange_example`: `t = 0.4 eV`, `U = 5 eV` gives `J = 0.128 eV`, and `J/k_B` lies
  between 1485 K and 1486 K.
* `lobe_identity`, `lobe_max`, `lobe_bound`: for the `n = 1` Mott lobe of the Bose–Hubbard model
  in mean-field theory, `f(x) = x(1−x)/(1+x)` satisfies `(3−2√2)(1+x) − x(1−x) = (x−(√2−1))²`,
  so `f ≤ 3 − 2√2` with equality at `x = √2 − 1`.
* `critical_ratio`: `z(3+2√2)` for `z = 6` lies between 34.9 and 35.0.
* `UJ_12_below`, `UJ_14_above`: with the deep-lattice approximation
  `U/J = (k a_s/√2)·e^{2√s}` (`a_s = 5.31 nm`, lattice light 852 nm), `U/J < 34.9` at
  `s = 12` and `U/J > 35` at `s = 14`, so the mean-field transition lies between 12 and 14 recoil
  energies.
* `greiner_within_error_bar`.

**Experimental axiom (our bar).** `greiner_measured`: the lattice depth at which Greiner et al.
(Nature 2002) observed the superfluid–Mott-insulator transition of ⁸⁷Rb lies between 12 and 14
recoil energies. The value "about 13 E_r" is quoted from memory; the ±1 E_r bar is ours.
Inputs from memory: the scattering length 5.31 nm, the lattice wavelength 852 nm, and the
deep-lattice formulas for `U` and `J` (approximations).
Not checked: the band-structure argument beyond electron counting, the perturbation theory itself,
the mean-field derivation of the lobe boundary, and the figure.
-/

namespace WikiPhysics.MottInsulator

noncomputable section

theorem coo_odd : Odd (27 + 8 : ℕ) := ⟨17, by norm_num⟩

theorem spin_dot_singlet : ((0 : ℝ) * (0 + 1) - 3 / 2) / 2 = -3 / 4 := by norm_num
theorem spin_dot_triplet : ((1 : ℝ) * (1 + 1) - 3 / 2) / 2 = 1 / 4 := by norm_num

theorem heisenberg_mapping (t U : ℝ) :
    4 * t ^ 2 / U * (-3 / 4 - 1 / 4) = -(4 * t ^ 2 / U) ∧ 4 * t ^ 2 / U * (1 / 4 - 1 / 4) = 0 := by
  constructor <;> ring

theorem superexchange_example :
    4 * (0.4 : ℝ) ^ 2 / 5 = 0.128 ∧ (1485 : ℝ) < 0.128 / 8.617333262e-5 ∧
      0.128 / 8.617333262e-5 < (1486 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem lobe_identity (x : ℝ) :
    (3 - 2 * Real.sqrt 2) * (1 + x) - x * (1 - x) = (x - (Real.sqrt 2 - 1)) ^ 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (-1 : ℝ) * h

theorem lobe_bound (x : ℝ) (hx : 0 ≤ x) : x * (1 - x) / (1 + x) ≤ 3 - 2 * Real.sqrt 2 := by
  have hp : (0 : ℝ) < 1 + x := by linarith
  rw [div_le_iff₀ hp]
  nlinarith [lobe_identity x, sq_nonneg (x - (Real.sqrt 2 - 1))]

theorem lobe_max :
    (Real.sqrt 2 - 1) * (1 - (Real.sqrt 2 - 1)) / (1 + (Real.sqrt 2 - 1)) = 3 - 2 * Real.sqrt 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have : 1 + (Real.sqrt 2 - 1) = Real.sqrt 2 := by ring
  rw [this, div_eq_iff (ne_of_gt hs)]
  linear_combination (1 : ℝ) * h

theorem sqrt2_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem critical_ratio : (34.9 : ℝ) < 6 * (3 + 2 * Real.sqrt 2) ∧ 6 * (3 + 2 * Real.sqrt 2) < 35.0 := by
  have h := sqrt2_bounds
  constructor <;> linarith [h.1, h.2]

/-- `k a_s / √2` with `k = 2π/λ`, `λ = 852 nm`, `a_s = 5.31 nm`. -/
def x0 : ℝ := 2 * Real.pi * 5.31 / 852 / Real.sqrt 2

/-- Deep-lattice estimate of `U/J` at depth `s` recoil energies. -/
def UJ (s : ℝ) : ℝ := x0 * Real.exp (2 * Real.sqrt s)

theorem x0_bounds : (0.02768 : ℝ) < x0 ∧ x0 < 0.02770 := by
  have h := sqrt2_bounds
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  unfold x0
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

theorem exp7_bounds : (1096.63 : ℝ) < Real.exp 7 ∧ Real.exp 7 < 1096.64 := by
  have e : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have a := Real.exp_one_gt_d9
  have b := Real.exp_one_lt_d9
  have p1 : (2.7182818283 : ℝ) ^ 7 < Real.exp 1 ^ 7 := pow_lt_pow_left₀ a (by norm_num) (by norm_num)
  have p2 : Real.exp 1 ^ 7 < (2.7182818286 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ b (Real.exp_pos 1).le (by norm_num)
  rw [e]
  constructor
  · calc (1096.63 : ℝ) < 2.7182818283 ^ 7 := by norm_num
      _ < _ := p1
  · calc Real.exp 1 ^ 7 < 2.7182818286 ^ 7 := p2
      _ < 1096.64 := by norm_num

theorem UJ_12_below : UJ 12 < 34.9 := by
  have hx := x0_bounds
  have he := exp7_bounds
  have hs : Real.sqrt 12 < 3.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlt : Real.exp (2 * Real.sqrt 12) < Real.exp 7 := Real.exp_lt_exp.mpr (by linarith)
  have hpos : (0 : ℝ) < Real.exp (2 * Real.sqrt 12) := Real.exp_pos _
  unfold UJ
  have : x0 * Real.exp (2 * Real.sqrt 12) < 0.02770 * 1096.64 := by
    apply mul_lt_mul'' hx.2 (by linarith) (by linarith) hpos.le
  linarith

theorem UJ_14_above : (35 : ℝ) < UJ 14 := by
  have hx := x0_bounds
  have he := exp7_bounds
  have hs : (3.74 : ℝ) < Real.sqrt 14 := by apply Real.lt_sqrt_of_sq_lt; norm_num
  have split : Real.exp (2 * Real.sqrt 14) = Real.exp 7 * Real.exp (2 * Real.sqrt 14 - 7) := by
    rw [← Real.exp_add]; congr 1; ring
  have lin : (2 * Real.sqrt 14 - 7) + 1 ≤ Real.exp (2 * Real.sqrt 14 - 7) := Real.add_one_le_exp _
  have h148 : (1.48 : ℝ) ≤ Real.exp (2 * Real.sqrt 14 - 7) := by linarith
  have hE : (1096.63 : ℝ) * 1.48 < Real.exp (2 * Real.sqrt 14) := by
    rw [split]
    nlinarith [mul_le_mul_of_nonneg_left h148 (Real.exp_pos 7).le, he.1]
  unfold UJ
  have : (0.02768 : ℝ) * (1096.63 * 1.48) < x0 * Real.exp (2 * Real.sqrt 14) := by
    apply mul_lt_mul'' hx.1 hE (by norm_num) (by norm_num)
  linarith

/-- Observed transition depth (recoil energies); our bar around "about 13 E_r". -/
axiom s_meas : ℝ
axiom greiner_measured : (12 : ℝ) < s_meas ∧ s_meas < 14

/-- The mean-field crossing `U/J = 6(3+2√2)` is bracketed by the same interval that contains the
measured depth: below it at 12 `E_r`, above it at 14 `E_r`. -/
theorem greiner_within_error_bar :
    UJ 12 < 6 * (3 + 2 * Real.sqrt 2) ∧ 6 * (3 + 2 * Real.sqrt 2) < UJ 14 ∧
      12 < s_meas ∧ s_meas < 14 := by
  have c := critical_ratio
  refine ⟨by linarith [UJ_12_below, c.1], by linarith [UJ_14_above, c.2],
    greiner_measured.1, greiner_measured.2⟩

end

end WikiPhysics.MottInsulator
