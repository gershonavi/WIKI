import WikiPhysics.Basic

/-!
# Earnshaw's theorem (משפט ארנשו)

Exact statements:
* `force_line`, `force_side`: the linear coefficients of the force on a charge between two equal charges, `-4K/a³` along the line
  (as a derivative) and `2K/a³` across it; `spring_sum`: 4 - 2 - 2 = 0;
* `no_three_springs`: three positive second derivatives cannot sum to zero (the core of the theorem);
* `mean_value_excludes_minimum`: a finite average equal to the central value excludes that all other values are larger;
* `laplacian_square`: one-component step behind `∇²(B²) = 2|∇B|²` for a harmonic component;
* `loop_window`: for a current loop the two stability conditions hold exactly for `1/7 < u² < 2/5`;
* `trace`: the three second derivatives of `B²/2` on the axis add up to `(3/2) B'²`.

Experiment (axioms): Berry and Geim 1997, levitation of a plastic sphere in a 16 T magnet, observed stable between `zLow` = 69 ± 1 mm
and `zHigh` = 86 ± 1 mm (published). `observed_inside_calculated`: both ends lie inside the calculated 67.5 - 87.5 mm,
up to the bar; `lies_above_centre`: the ferromagnetic guess that the sphere sits at the field maximum (z = 0) is excluded.
The field product needed for water, 1400 T²/m, is computed from handbook constants.

Not checked: Gauss's law and the mean value property for harmonic functions in space, the traps in the table.
* `thomson_spring`, `paul_average` (product of the forced ripple with the drive: coefficient −k²/(2mΩ²) with mean cos² = 1/2), `penning_drift`, `train_time`.
-/

namespace WikiPhysics.EarnshawTheorem

noncomputable section

theorem force_line (K a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun x => K * ((a + x) ^ 2)⁻¹ - K * ((a - x) ^ 2)⁻¹) (-(4 * K / a ^ 3)) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => (a + x) ^ 2) (2 * a) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add a).pow 2
    simpa using this
  have h2 : HasDerivAt (fun x : ℝ => (a - x) ^ 2) (-(2 * a)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_sub a).pow 2
    simpa using this
  have n1 : (a + 0) ^ 2 ≠ 0 := by simpa using ha
  have n2 : (a - 0) ^ 2 ≠ 0 := by simpa using ha
  convert ((h1.inv n1).const_mul K).sub ((h2.inv n2).const_mul K) using 1
  simp only [add_zero, sub_zero]
  field_simp
  ring

theorem force_side (K a y : ℝ) (ha : a ≠ 0) : 2 * (K / a ^ 2 * (y / a)) = 2 * K / a ^ 3 * y := by
  field_simp

theorem spring_sum (K a : ℝ) : 4 * K / a ^ 3 + -(2 * K / a ^ 3) + -(2 * K / a ^ 3) = 0 := by ring

theorem numbers : (35.9 : ℝ) < 4 * (8.98755e9 * 1e-6 * 1e-6) / 0.1 ^ 3 ∧ (4 : ℝ) * (8.98755e9 * 1e-6 * 1e-6) / 0.1 ^ 3 < 36 := by
  constructor <;> norm_num

theorem no_three_springs (p q r : ℝ) (h : p + q + r = 0) : ¬ (0 < p ∧ 0 < q ∧ 0 < r) := by
  rintro ⟨h1, h2, h3⟩
  linarith

theorem mean_value_excludes_minimum (n : ℕ) (hn : 0 < n) (f : Fin n → ℝ) (c : ℝ) (hm : ∑ i, f i = n * c) :
    ¬ ∀ i, c < f i := by
  intro h
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h1 : ∑ _i : Fin n, c < ∑ i, f i := Finset.sum_lt_sum_of_nonempty hne (fun i _ => h i)
  rw [hm] at h1
  simp at h1

/-- `b, bx, by', bz` are a field component and its first derivatives, `sx, sy, sz` its second derivatives with zero sum -/
theorem laplacian_square (b bx b_y bz sx sy sz : ℝ) (h : sx + sy + sz = 0) :
    (2 * bx ^ 2 + 2 * b * sx) + (2 * b_y ^ 2 + 2 * b * sy) + (2 * bz ^ 2 + 2 * b * sz) = 2 * (bx ^ 2 + b_y ^ 2 + bz ^ 2) := by
  linear_combination 2 * b * h

/-- with `w = u²`: B'² → 9w, B B'' → 12w - 3 -/
theorem loop_window (w : ℝ) : (0 < 9 * w + (12 * w - 3) ∧ 0 < 9 * w - 2 * (12 * w - 3)) ↔ (1 / 7 < w ∧ w < 2 / 5) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

theorem window_numbers : (0.377 : ℝ) ^ 2 < 1 / 7 ∧ (1 : ℝ) / 7 < 0.378 ^ 2 ∧ (0.632 : ℝ) ^ 2 < 2 / 5 ∧ (2 : ℝ) / 5 < 0.633 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `p = B'`, `s = B B''`: second derivatives of `B²/2`, one vertical and two horizontal (each `(p² - 2s)/4`) -/
theorem trace (p s : ℝ) : (p ^ 2 + s) + 2 * ((p ^ 2 - 2 * s) / 4) = 3 / 2 * p ^ 2 := by ring

theorem water : (1399 : ℝ) < 1.256637e-6 * 1000 * 9.81 / 8.8e-6 ∧ (1.256637e-6 : ℝ) * 1000 * 9.81 / 8.8e-6 < 1402 := by
  constructor <;> norm_num

/-! ## Levitation in the 16 T magnet -/

axiom zLow : ℝ
axiom zLow_bar : (pm 69 1).mem zLow
axiom zHigh : ℝ
axiom zHigh_bar : (pm 86 1).mem zHigh

theorem observed_inside_calculated : (67.5 : ℝ) < zLow ∧ zHigh < 87.5 := by
  have h1 : (69 - 1 : ℝ) ≤ zLow := zLow_bar.1
  have h2 : zHigh ≤ (86 + 1 : ℝ) := zHigh_bar.2
  constructor <;> linarith

theorem lies_above_centre : (0 : ℝ) < zLow ∧ (15 : ℝ) ≤ zHigh - zLow := by
  have h1 : (69 - 1 : ℝ) ≤ zLow := zLow_bar.1
  have h2 : zLow ≤ (69 + 1 : ℝ) := zLow_bar.2
  have h3 : (86 - 1 : ℝ) ≤ zHigh := zHigh_bar.1
  constructor <;> linarith

theorem thomson_spring : |(8.98755e9 * (1.602177e-19) ^ 2 / (1e-10) ^ 3 : ℝ) - 231| < 1 ∧
    (2.5e15 * (2 * 3.1416)) ^ 2 < (231 / 9.109e-31 : ℝ) ∧ (231 / 9.109e-31 : ℝ) < (2.55e15 * (2 * 3.1415)) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num
  · norm_num
theorem paul_average (k X m W : ℝ) (hm : m ≠ 0) (hW : W ≠ 0) :
    k * (-(k * X) / (m * W ^ 2)) * (1 / 2) = -(k ^ 2 / (2 * m * W ^ 2)) * X := by
  field_simp
theorem penning_drift : |(190.7 ^ 2 / (2 * 139953) : ℝ) - 0.13| < 0.001 := by rw [abs_lt]; constructor <;> norm_num
theorem train_time : (0.0225 : ℝ) ^ 2 < 0.01 / (2 * 9.81) ∧ (0.01 / (2 * 9.81) : ℝ) < 0.0226 ^ 2 := by constructor <;> norm_num

end

end WikiPhysics.EarnshawTheorem
