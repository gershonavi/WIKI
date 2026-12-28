import WikiPhysics.Basic

/-!
# Stereopsis (ראייה כיוונית)

No experimental axiom: the threshold of 10 arcseconds and the interocular distance of 65 mm are typical values of a
quantity that varies between people, so no error bar is claimed. The prevalence of 7 % is quoted, not checked.

Proved:
* `disparity`: `I/d - I/(d+x) = I x / (d (d+x))`; `disparity_bounds`: it lies below the approximation `I x/d²`;
* `needle`, `depth_step`, `far_limit`: the worked numbers (small-angle approximation, 206265 arcseconds per radian);
* `matchings`: `10! = 3628800`; `shift_example`: the five-element correlation example;
* `machine_stereo`: `f B / disparity = 5 m`.
-/

namespace WikiPhysics.Stereopsis

theorem disparity (I d x : ℝ) (hd : d ≠ 0) (h : d + x ≠ 0) : I / d - I / (d + x) = I * x / (d * (d + x)) := by
  field_simp
  ring

theorem disparity_bounds (I d x : ℝ) (hI : 0 < I) (hd : 0 < d) (hx : 0 < x) :
    0 < I * x / (d * (d + x)) ∧ I * x / (d * (d + x)) < I * x / d ^ 2 := by
  constructor
  · positivity
  · apply div_lt_div_of_pos_left (by positivity) (by positivity)
    nlinarith

/-- needle at 40 cm, thread at 41 cm: minutes of arc -/
theorem needle : (13.6 : ℝ) < 0.065 * 0.01 / (0.40 * 0.41) * 206265 / 60 ∧
    (0.065 * 0.01 / (0.40 * 0.41) * 206265 / 60 : ℝ) < (13.7 : ℝ) := by norm_num

/-- smallest depth step in mm at 0.4 m, 1 m and 10 m -/
theorem depth_step : (0.119 : ℝ) < 10 / 206265 * 0.4 ^ 2 / 0.065 * 1000 ∧
    (10 / 206265 * 0.4 ^ 2 / 0.065 * 1000 : ℝ) < (0.120 : ℝ) ∧
    (0.74 : ℝ) < 10 / 206265 * 1 ^ 2 / 0.065 * 1000 ∧ (10 / 206265 * 1 ^ 2 / 0.065 * 1000 : ℝ) < (0.75 : ℝ) ∧
    (74 : ℝ) < 10 / 206265 * 10 ^ 2 / 0.065 * 1000 ∧ (10 / 206265 * 10 ^ 2 / 0.065 * 1000 : ℝ) < (75 : ℝ) := by norm_num

/-- distance in metres beyond which a point cannot be told from infinity -/
theorem far_limit : (1340 : ℝ) < 0.065 / (10 / 206265) ∧ (0.065 / (10 / 206265) : ℝ) < (1341 : ℝ) := by norm_num

theorem matchings : Nat.factorial 10 = 3628800 := by norm_num [Nat.factorial]

/-- left row 1 0 1 1 0, right row 0 1 0 1 1: agreements at shift 0 (5 places) and at shift 1 (4 places) -/
theorem shift_example :
    (List.zipWith (fun a b => if a = b then 1 else 0) [1, 0, 1, 1, 0] [0, 1, 0, 1, 1]).sum = 1 ∧
    (List.zipWith (fun a b => if a = b then 1 else 0) [1, 0, 1, 1] [1, 0, 1, 1]).sum = 4 := by decide

theorem machine_stereo : (1000 * 0.12 / 24 : ℝ) = 5 := by norm_num

end WikiPhysics.Stereopsis
