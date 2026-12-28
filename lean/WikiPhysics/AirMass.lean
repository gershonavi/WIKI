import WikiPhysics.Basic

/-!
# Air mass in astronomy (מסת אוויר (אסטרונומיה))

**No experimental axiom.** Air-mass tables are computed from a model atmosphere, not measured; the article compares models
with each other. The reference value at the horizon, 37.92, is the published fitting formula of Kasten and Young (1989) and
is used here as a decimal input.

Checked:
* `plane_parallel`: path `dh/cos z` in every layer gives `1/cos z`;
* `scale_height`: `P₀/(ρ₀ g) = 8435 m`;
* `shell_solves`: the shell formula satisfies the cosine-law quadratic; `shell_zenith`, `shell_horizon_value` (38.9);
* `shell_close_to_reference`: within 3 % of 37.92, while `isothermal_low`: the exponential model `√(πR/2H) = 34.4` is lower;
* `shell_75`, `shell_85` with decimal cosines; extinction line `langley`; `am15`.

Not checked: the empirical formula itself (a non-integer power), refraction, the approximation `h ≈ s²/2R` and the Gaussian
integral, the ratios of brightness at sunset.
* `first_correction_75`, `first_correction_85`: sec z − sec z tan² z/(2r). `refraction_ratio`: (n₀−1)R/H = 0.21 and `refracted_horizon`: √(πR'/2H) is 38.7 for 0.21 and 37.8 for 0.17, on either side of 37.92.
* `hour_angle`, `kasten_young_80`, `dispersion`: worked numbers; the powers 16.07995^(−1.6364) and the refractive indices are decimal inputs. Mauna Kea extinction (0.358, 0.198, 0.119 mag) is from the Keck table.
-/

namespace WikiPhysics.AirMass

noncomputable section

theorem plane_parallel (N c : ℝ) (hN : N ≠ 0) (hc : c ≠ 0) : (N / c) / N = 1 / c := by
  field_simp

theorem scale_height : (8434 : ℝ) < 101325 / (1.225 * 9.80665) ∧ 101325 / (1.225 * 9.80665) < (8435 : ℝ) := by
  constructor <;> norm_num

/-- air mass of a uniform shell; `r = R/H`, `c = cos z` -/
def X (r c : ℝ) : ℝ := Real.sqrt ((r * c) ^ 2 + 2 * r + 1) - r * c

/-- `(R+H)² = R² + s² + 2 R s cos z` with `s = X H`, `R = r H` -/
theorem shell_solves (r c H : ℝ) (hr : 0 ≤ r) :
    (r * H + H) ^ 2 = (r * H) ^ 2 + (X r c * H) ^ 2 + 2 * (r * H) * (X r c * H) * c := by
  have h : Real.sqrt ((r * c) ^ 2 + 2 * r + 1) ^ 2 = (r * c) ^ 2 + 2 * r + 1 := Real.sq_sqrt (by positivity)
  unfold X
  linear_combination (-(H ^ 2)) * h

theorem shell_zenith (r : ℝ) (hr : 0 ≤ r) : X r 1 = 1 := by
  unfold X
  have h : (r * 1) ^ 2 + 2 * r + 1 = (r + 1) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by linarith)]
  ring

def r0 : ℝ := 6371 / 8.435

lemma sqrt_between (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (h1 : a ^ 2 < x) (h2 : x < b ^ 2) :
    a < Real.sqrt x ∧ Real.sqrt x < b := by
  constructor
  · exact (Real.lt_sqrt ha).2 h1
  · exact (Real.sqrt_lt' hb).2 h2

theorem shell_horizon_value : (38.87 : ℝ) < X r0 0 ∧ X r0 0 < (38.89 : ℝ) := by
  unfold X r0
  have h := sqrt_between 38.87 38.89 ((6371 / 8.435 * 0) ^ 2 + 2 * (6371 / 8.435) + 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  constructor <;> linarith [h.1, h.2]

theorem shell_close_to_reference : |X r0 0 - 37.92| < 0.03 * 37.92 := by
  obtain ⟨a, b⟩ := shell_horizon_value
  rw [abs_lt]; constructor <;> linarith

theorem shell_75 : (3.82 : ℝ) < X r0 0.258819 ∧ X r0 0.258819 < (3.84 : ℝ) := by
  unfold X r0
  have h := sqrt_between (6371 / 8.435 * 0.258819 + 3.82) (6371 / 8.435 * 0.258819 + 3.84)
    ((6371 / 8.435 * 0.258819) ^ 2 + 2 * (6371 / 8.435) + 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith [h.1, h.2]

theorem shell_85 : (10.6 : ℝ) < X r0 0.0871557 ∧ X r0 0.0871557 < (10.65 : ℝ) := by
  unfold X r0
  have h := sqrt_between (6371 / 8.435 * 0.0871557 + 10.6) (6371 / 8.435 * 0.0871557 + 10.65)
    ((6371 / 8.435 * 0.0871557) ^ 2 + 2 * (6371 / 8.435) + 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith [h.1, h.2]

theorem isothermal_low : (34.3 : ℝ) < Real.sqrt (Real.pi * r0 / 2) ∧ Real.sqrt (Real.pi * r0 / 2) < (34.5 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold r0
  apply sqrt_between _ _ _ (by norm_num) (by norm_num)
  · norm_num; linarith
  · norm_num; linarith

/-- two observations determine the slope and the value outside the atmosphere -/
theorem langley (m0 k : ℝ) (h1 : m0 + k * 1 = 5.20) (h2 : m0 + k * 2 = 5.40) : k = 0.20 ∧ m0 = 5.00 := by
  constructor <;> linarith

/-- `cos 48.19° = 2/3` -/
theorem am15 : 1 / (2 / 3 : ℝ) = 1.5 := by norm_num

theorem first_correction_75 : |(3.8637 - 3.8637 * 13.928 / (2 * 755.3) : ℝ) - 3.828| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem first_correction_85 : |(11.474 - 11.474 * 130.65 / (2 * 755.3) : ℝ) - 10.48| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem refraction_ratio : |(2.77e-4 * 6371 / 8.435 : ℝ) - 0.21| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem refracted_horizon : ((38.6 : ℝ) < Real.sqrt (Real.pi * (r0 / 0.79) / 2) ∧ Real.sqrt (Real.pi * (r0 / 0.79) / 2) < (38.8 : ℝ)) ∧
    ((37.7 : ℝ) < Real.sqrt (Real.pi * (r0 / 0.83) / 2) ∧ Real.sqrt (Real.pi * (r0 / 0.83) / 2) < (37.9 : ℝ)) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold r0
  constructor
  · apply sqrt_between _ _ _ (by norm_num) (by norm_num)
    · norm_num; linarith
    · norm_num; linarith
  · apply sqrt_between _ _ _ (by norm_num) (by norm_num)
    · norm_num; linarith
    · norm_num; linarith

theorem hour_angle : |((0.5 - 0.5299 ^ 2) / 0.8480 ^ 2 : ℝ) - 0.305| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem kasten_young_80 : |(1 / (0.17365 + 0.50572 * 0.01062) : ℝ) - 5.59| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem dispersion : |((2.8275e-4 - 2.7579e-4) * 1.73205 * 206265 : ℝ) - 2.5| < 0.03 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.AirMass
