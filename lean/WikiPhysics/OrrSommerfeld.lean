import WikiPhysics.Basic

/-!
# Orr–Sommerfeld equation (משוואת אור–זומרפלד)

* **Uniform flow**: for `φ = e^{iky}` (`φ'' = −k²φ`, `φ'''' = k⁴φ`) the equation is satisfied exactly by
  `c = U − i (k² + α²)/(α Re)`.
* **Fluid at rest between walls**: the even mode `cos βy/cos β − cosh αy/cosh α` vanishes at the wall.
* **Squire's transformation**: `α' = √(α²+β²)`, `α'Re' = α Re` implies `Re' ≤ Re`.
* **Non-normal toy system**: `u = R(e^{−t/R} − e^{−2t/R})` solves `u' = −u/R + e^{−2t/R}`, never exceeds
  `R/4`, and reaches it when `e^{−t/R} = ½`.
* Worked numbers for the channel and the flat plate.

**No experimental axiom**: the article compares with experiment only qualitatively. The critical values
`Re_c = 5772.22`, `α_c = 1.0206` (Orszag 1971) are results of a numerical calculation, quoted and
re-computed in the script of the figure, and are not proved here.
-/

namespace WikiPhysics.OrrSommerfeld

open Real

noncomputable section

/-- left side minus right side of the equation for `φ = 1·e^{iky}`, `U'' = 0` -/
theorem uniform_flow (U k α Re : ℂ) (hα : α ≠ 0) (hR : Re ≠ 0) :
    let c' := U - Complex.I * (k ^ 2 + α ^ 2) / (α * Re)
    (U - c') * (-k ^ 2 - α ^ 2) = (k ^ 4 + 2 * α ^ 2 * k ^ 2 + α ^ 4) / (Complex.I * α * Re) := by
  intro c'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have e1 : U - c' = Complex.I * (k ^ 2 + α ^ 2) / (α * Re) := by simp [c']
  rw [e1, eq_div_iff (mul_ne_zero (mul_ne_zero hI hα) hR)]
  field_simp
  linear_combination (-(k ^ 2 + α ^ 2) ^ 2) * hI2

theorem wall_mode (α β : ℝ) (h1 : Real.cos β ≠ 0) :
    Real.cos (β * 1) / Real.cos β - Real.cosh (α * 1) / Real.cosh α = 0 := by
  have h2 : Real.cosh α ≠ 0 := (Real.cosh_pos α).ne'
  rw [mul_one, mul_one, div_self h1, div_self h2, sub_self]
theorem rest_decay : |(2.883 : ℝ) ^ 2 + 1 - 9.31| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Squire -/

theorem squire (α β Re α' Re' : ℝ) (hα : 0 < α) (hR : 0 < Re) (h' : 0 < α')
    (h1 : α' ^ 2 = α ^ 2 + β ^ 2) (h2 : α' * Re' = α * Re) : Re' ≤ Re := by
  have h3 : α ≤ α' := by nlinarith [sq_nonneg β]
  have h4 : Re' = α * Re / α' := by field_simp; linarith
  rw [h4, div_le_iff₀ h', mul_comm Re α']
  exact mul_le_mul_of_nonneg_right h3 hR.le

theorem oblique_45 : 8162 < 5772.22 * √2 ∧ 5772.22 * √2 < 8164 := by
  have a : (1.4142 : ℝ) < √2 := by apply Real.lt_sqrt_of_sq_lt; norm_num
  have b : √2 < (1.4143 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> norm_num at a b ⊢ <;> linarith

/-! ## Transient growth -/

def u (R t : ℝ) : ℝ := R * (Real.exp (-t / R) - Real.exp (-2 * t / R))

theorem u_solves (R t : ℝ) (hR : R ≠ 0) :
    HasDerivAt (u R) (-(u R t) / R + Real.exp (-2 * t / R)) t := by
  have h1 : HasDerivAt (fun t : ℝ => -t / R) (-1 / R) t := (hasDerivAt_id' t).neg.div_const R
  have h2 : HasDerivAt (fun t : ℝ => -2 * t / R) (-2 / R) t := by
    have := ((hasDerivAt_id' t).const_mul (-2)).div_const R
    simpa using this
  have h3 := (h1.exp.sub h2.exp).const_mul R
  have e : -(u R t) / R + Real.exp (-2 * t / R) =
      R * (Real.exp (-t / R) * (-1 / R) - Real.exp (-2 * t / R) * (-2 / R)) := by
    unfold u; field_simp; ring
  rw [e]; exact h3

theorem square_mode (R t : ℝ) : Real.exp (-2 * t / R) = Real.exp (-t / R) ^ 2 := by
  rw [sq, ← Real.exp_add]; congr 1; ring

theorem u_le (R t : ℝ) (hR : 0 < R) : u R t ≤ R / 4 := by
  unfold u; rw [square_mode]
  nlinarith [mul_nonneg hR.le (sq_nonneg (Real.exp (-t / R) - 1 / 2))]
theorem u_peak (R t : ℝ) (h : Real.exp (-t / R) = 1 / 2) : u R t = R / 4 := by
  unfold u; rw [square_mode, h]; ring
theorem energy_gain : ((1000 : ℝ) / 4) ^ 2 = 62500 := by norm_num

/-! ## Numbers -/

theorem growth_time : |(1 : ℝ) / 0.00374 - 267| < 1 ∧ |(0.2375 : ℝ) * 267 - 64| < 1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)
theorem water_channel : |(5772 : ℝ) * 1e-6 / 0.005 - 1.154| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem mean_definition : (4 / 3 : ℝ) * 5772 = 7696 := by norm_num
theorem plate_position : |((520 : ℝ) / 1.7208) ^ 2 * 1.5e-5 / 10 - 0.137| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem plate_frequency : 244 < 0.40 * 0.30 * 10 / (2 * π * 0.00078) ∧
    0.40 * 0.30 * 10 / (2 * π * 0.00078) < 246 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  have hp : 0 < 2 * π * 0.00078 := by norm_num; linarith
  constructor
  · rw [lt_div_iff₀ hp]; norm_num; linarith
  · rw [div_lt_iff₀ hp]; norm_num; linarith

end

end WikiPhysics.OrrSommerfeld
