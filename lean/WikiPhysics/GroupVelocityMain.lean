import WikiPhysics.Basic

/-!
# Group velocity — מהירות חבורה

**Experimental axiom:** Michelson's ratio of the speed of light in vacuum to that in carbon disulfide, 1.758 ± 0.02 (1885; value and
uncertainty as given in Encyclopædia Britannica, 11th ed., vol. 16).
* `group_index_within_error_bar`: n_g = 3n − 2A for n = A + B/λ², with n = 1.64 and the indices 1.618 (656 nm), 1.652 (486 nm), lies inside.
  The two indices are from memory (standard tables).
* `phase_index_outside_error_bar`: the refractive index 1.64 lies outside.

Theory: `beats`, `chain_rule` (v_g = v_p + k dv_p/dk), `deep_water`, `power_law` (v_g = α v_p), `plasma`, `relativistic_particle`, `newton_particle`,
`group_index`, `kelvin_angle` (tan α ≤ 1/(2√2)), `kelvin_sine`. Arithmetic: `swell`, `tsunami`, `pulse`, `fibre`, `pulsar`.

**Not checked:** the general packet, the Gaussian broadening formula, signal and front velocity, the Sellmeier values of silica.
-/

namespace WikiPhysics.GroupVelocityMain

noncomputable section

axiom ratio_CS2 : ℝ
axiom ratio_CS2_bar : (pm 1.758 0.02).mem ratio_CS2

def B : ℝ := (1.652 - 1.618) / (1 / 0.486 ^ 2 - 1 / 0.656 ^ 2)
def A : ℝ := 1.618 - B / 0.656 ^ 2

theorem group_index_within_error_bar : (pm 1.758 0.02).mem (3 * 1.64 - 2 * A) := by
  unfold A B
  constructor
  · show (1.758 : ℝ) - 0.02 ≤ _
    norm_num
  · show _ ≤ (1.758 : ℝ) + 0.02
    norm_num

theorem phase_index_outside_error_bar : (1.64 : ℝ) < ratio_CS2 - 0.09 := by
  have h : (1.758 : ℝ) - 0.02 ≤ ratio_CS2 := ratio_CS2_bar.1
  linarith

theorem beats (a b : ℝ) : Real.cos a + Real.cos b = 2 * Real.cos ((a + b) / 2) * Real.cos ((a - b) / 2) := Real.cos_add_cos a b

theorem chain_rule (vp : ℝ → ℝ) (d k : ℝ) (h : HasDerivAt vp d k) : HasDerivAt (fun q => vp q * q) (vp k + k * d) k := by
  have h1 := h.mul (hasDerivAt_id' k)
  convert h1 using 1
  ring

/-- ω = √(g k): v_g = ½ √(g k)/k -/
theorem deep_water (g k : ℝ) (hg : 0 < g) (hk : 0 < k) :
    HasDerivAt (fun q => Real.sqrt (g * q)) (1 / 2 * (Real.sqrt (g * k) / k)) k := by
  have hpos : 0 < g * k := mul_pos hg hk
  have h1 : HasDerivAt (fun q : ℝ => g * q) g k := by simpa using (hasDerivAt_id' k).const_mul g
  have h2 := h1.sqrt hpos.ne'
  convert h2 using 1
  have hs : Real.sqrt (g * k) ^ 2 = g * k := Real.sq_sqrt hpos.le
  have hs0 : Real.sqrt (g * k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [eq_div_iff (mul_ne_zero two_ne_zero hs0)]
  have : 1 / 2 * (Real.sqrt (g * k) / k) * (2 * Real.sqrt (g * k)) = Real.sqrt (g * k) ^ 2 / k := by ring
  rw [this, hs]
  field_simp

theorem power_law (C k : ℝ) (n : ℕ) (hk : k ≠ 0) : C * ((n + 1 : ℕ) * k ^ n) = (n + 1 : ℕ) * (C * k ^ (n + 1) / k) := by
  rw [pow_succ]; field_simp

/-- implicit differentiation of ω² = ω_p² + c²k² -/
theorem plasma (w k c' vg : ℝ) (hw : w ≠ 0) (hk : k ≠ 0) (h : 2 * w * vg = 2 * c' ^ 2 * k) : w / k * vg = c' ^ 2 := by
  have h1 : w * vg = c' ^ 2 * k := by linarith
  rw [div_mul_eq_mul_div, h1, mul_div_assoc, div_self hk, mul_one]

theorem relativistic_particle (m v c' g : ℝ) (hg : g ≠ 0) (hm : m ≠ 0) (hc : c' ≠ 0) :
    (g * m * v) * c' ^ 2 / (g * m * c' ^ 2) = v := by
  first | (field_simp; done) | (field_simp; ring1)

theorem newton_particle (m p : ℝ) : HasDerivAt (fun q : ℝ => q ^ 2 / (2 * m)) (p / m) p := by
  have h1 := (hasDerivAt_pow 2 p).div_const (2 * m)
  convert h1 using 1
  norm_num
  rw [mul_div_mul_left _ _ (two_ne_zero)]

theorem group_index (a b l : ℝ) (hl : l ≠ 0) : (a + b / l ^ 2) + l * (2 * b / l ^ 3) = 3 * (a + b / l ^ 2) - 2 * a := by
  first | (field_simp; ring1) | field_simp

/-- t/(1+2t²) ≤ 1/s with s = 2√2 -/
theorem kelvin_angle (t s : ℝ) (hs : 0 < s) (h8 : s ^ 2 = 8) : t / (1 + 2 * t ^ 2) ≤ 1 / s := by
  rw [div_le_div_iff₀ (by positivity) hs]
  have e : (s * t) ^ 2 = 8 * t ^ 2 := by rw [mul_pow, h8]
  nlinarith [sq_nonneg (s * t - 2)]

theorem kelvin_sine : (1 / 3 : ℝ) ^ 2 / (1 - (1 / 3) ^ 2) = 1 / 8 := by norm_num

theorem swell : |9.81 * 20 / (4 * 3.14159) - (15.61 : ℝ)| < 0.01 ∧ |5e6 / 15.61 / 86400 - (3.71 : ℝ)| < 0.01 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem tsunami : (198 : ℝ) ^ 2 < 9.81 * 4000 ∧ 9.81 * 4000 < (198.1 : ℝ) ^ 2 := by constructor <;> norm_num

theorem pulse : |4 * 0.693147 * 361.6 / 10 ^ 2 - (10.03 : ℝ)| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem fibre : |1.4626 * 1e6 / c - (4.879e-3 : ℝ)| < 1e-6 := by unfold c; rw [abs_lt]; constructor <;> norm_num

theorem pulsar : |4.149 * 56.8 * (1 / 0.4 ^ 2 - 1 / 1.4 ^ 2) - (1352.7 : ℝ)| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.GroupVelocityMain
