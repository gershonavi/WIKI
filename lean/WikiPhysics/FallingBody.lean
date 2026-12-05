import WikiPhysics.Basic

/-!
# Equations for a falling body

Checks for the Hebrew article "משוואות לגוף נופל":

* `d(t) = g t²/2` has derivative `g t`; `v² = 2 g d`; `t = √(2d/g)`; the time-average speed is
  `g t / 2 = v/2`;
* Galileo's odd-number rule: distances in successive equal intervals are `1, 3, 5, …`
  (`(n+1)² - n² = 2n + 1`); strobe at 20 Hz: the first interval is 12.25 mm;
* worked examples: 4.9 m after 1 s and 19.6 m after 2 s (with `g = 9.8`);
* constant-`g` versus inverse-square impact speed: the ratio is `√(1 + d/R)`; for `d = 10 km` this is
  0.08 % too high; for a fall from 42 164 km *altitude* the exact speed is 36 % of the constant-`g`
  one (the "64 %" in the source article), whereas from geostationary altitude (35 786 km) the
  constant-`g` value is 157 % too high;
* quadratic drag: `v = v_t tanh(g t / v_t)` solves `v' = g(1 - v²/v_t²)`, and `tanh x = 1/2, 0.9, 0.99`
  exactly when `e^{2x} = 3, 19, 199`;
* radial fall from rest: the time formula gives 0 at the start and `(π/2)√(r³/2μ)` at the centre;
  if the Moon stopped in its orbit it would hit the Earth after ≈ 4.82 days.
-/

namespace WikiPhysics.FallingBody

open WikiPhysics

/-! ## Constant gravity -/

theorem distance_deriv (g t : ℝ) : HasDerivAt (fun s => g * s ^ 2 / 2) (g * t) t := by
  have h := ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (g / 2)
  have e : (fun s : ℝ => g * s ^ 2 / 2) = (fun s => g / 2 * (id s * id s)) := by
    funext s; simp only [id]; ring
  rw [e]
  convert h using 1
  simp only [id]; ring

theorem v_sq (g t : ℝ) : (g * t) ^ 2 = 2 * g * (g * t ^ 2 / 2) := by ring

theorem fall_time (g d : ℝ) (hg : 0 < g) (hd : 0 ≤ d) :
    g * (Real.sqrt (2 * d / g)) ^ 2 / 2 = d := by
  rw [Real.sq_sqrt (div_nonneg (by linarith) hg.le)]
  field_simp <;> ring

/-- Average speed over `[0, t]`: `(g t²/2)/t = g t/2`, half the final speed. -/
theorem average_speed (g t : ℝ) (ht : t ≠ 0) : (g * t ^ 2 / 2) / t = g * t / 2 := by
  field_simp <;> ring

theorem odd_numbers (n : ℝ) : (n + 1) ^ 2 - n ^ 2 = 2 * n + 1 := by ring

theorem strobe : (9.8 : ℝ) * 0.05 ^ 2 / 2 = 0.01225 := by norm_num

theorem examples : (9.8 : ℝ) * 1 ^ 2 / 2 = 4.9 ∧ (9.8 : ℝ) * 2 ^ 2 / 2 = 19.6 := by
  constructor <;> norm_num

/-! ## Constant g versus inverse-square gravity -/

/-- With `g = GM/R²`, `2gd / (2GM(1/R - 1/(R+d))) = 1 + d/R`. -/
theorem ratio_sq (GM R d : ℝ) (hGM : GM ≠ 0) (hR : 0 < R) (hd : 0 < d) :
    (2 * (GM / R ^ 2) * d) / (2 * GM * (1 / R - 1 / (R + d))) = 1 + d / R := by
  have h0 : R ≠ 0 := hR.ne'
  have h1 : R + d ≠ 0 := by linarith
  have h2 : 1 / R - 1 / (R + d) = d / (R * (R + d)) := by field_simp <;> ring
  have hdd : d ≠ 0 := hd.ne'
  rw [h2]
  field_simp <;> ring

/-- 10 km: `√(1 + 10/6371)` exceeds 1 by less than 0.08 %. -/
theorem ten_km : Real.sqrt (1 + 10 / 6371) < 1.0008 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Altitude 42 164 km: exact/constant = `√(6371/48535)` ≈ 0.362, i.e. 64 % less. -/
theorem altitude_42164 : 0.36 < Real.sqrt (6371 / (6371 + 42164)) ∧
    Real.sqrt (6371 / (6371 + 42164)) < 0.37 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Geostationary altitude 35 786 km: the constant-`g` value is 2.57 times the exact one. -/
theorem geostationary : 2.57 < Real.sqrt ((6371 + 35786) / 6371) ∧
    Real.sqrt ((6371 + 35786) / 6371) < 2.58 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ## Quadratic drag -/

/-- `v(t) = v_t sinh(ct)/cosh(ct)` with `c = g/v_t` satisfies `v' = g(1 - v²/v_t²)`. -/
theorem drag_ode (g vt t : ℝ) (hv : vt ≠ 0) :
    HasDerivAt (fun s => vt * (Real.sinh (g / vt * s) / Real.cosh (g / vt * s)))
      (g * (1 - (vt * (Real.sinh (g / vt * t) / Real.cosh (g / vt * t))) ^ 2 / vt ^ 2)) t := by
  set c := g / vt with hc
  have hcosh : 0 < Real.cosh (c * t) := Real.cosh_pos _
  have hl : HasDerivAt (fun s => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  have hs := (Real.hasDerivAt_sinh (c * t)).comp t hl
  have hch := (Real.hasDerivAt_cosh (c * t)).comp t hl
  have hq := (hs.div hch hcosh.ne').const_mul vt
  have key : vt * ((Real.cosh (c * t) * c * Real.cosh (c * t) - Real.sinh (c * t) * (Real.sinh (c * t) * c)) /
      Real.cosh (c * t) ^ 2) =
      g * (1 - (vt * (Real.sinh (c * t) / Real.cosh (c * t))) ^ 2 / vt ^ 2) := by
    have hC : Real.cosh (c * t) ≠ 0 := hcosh.ne'
    have hg : g = c * vt := by rw [hc]; field_simp
    rw [hg]
    field_simp <;> ring
  exact hq.congr_deriv key

/-- `tanh x = (e^{2x} - 1)/(e^{2x} + 1)`; so `tanh x = 1/2` iff `e^{2x} = 3`. -/
theorem tanh_half (E : ℝ) (hE : 0 < E) : (E - 1) / (E + 1) = 1 / 2 ↔ E = 3 := by
  have : E + 1 ≠ 0 := by linarith
  constructor
  · intro h; field_simp at h; linarith
  · intro h; subst h; norm_num

theorem tanh_ninety : ((19 : ℝ) - 1) / (19 + 1) = 0.9 ∧ ((199 : ℝ) - 1) / (199 + 1) = 0.99 := by
  constructor <;> norm_num

/-! ## Radial fall -/

/-- At `x = r` the elapsed time is zero. -/
theorem radial_start :
    Real.pi / 2 - Real.arcsin (Real.sqrt 1) + Real.sqrt (1 * (1 - 1)) = 0 := by
  simp [Real.arcsin_one]

/-- At `x = 0` the bracket equals `π/2`. -/
theorem radial_end :
    Real.pi / 2 - Real.arcsin (Real.sqrt 0) + Real.sqrt (0 * (1 - 0)) = Real.pi / 2 := by
  simp

/-- The Moon stopped in its orbit (r = 384 400 km, μ = μ_E + μ_M): collision after 4.80–4.85 days. -/
noncomputable def moonX : ℝ := (3.844e8) ^ 3 / (2 * (3.986004418e14 + 4.9048695e12))

theorem moon_fall :
    4.8 * 86400 < Real.pi / 2 * Real.sqrt moonX ∧ Real.pi / 2 * Real.sqrt moonX < 4.85 * 86400 := by
  have hX1 : (265298 : ℝ) < Real.sqrt moonX := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num [moonX]
  have hX2 : Real.sqrt moonX < (265300 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [moonX]
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 := mul_lt_mul_of_pos_left hX1 Real.pi_pos
  have q2 := mul_lt_mul_of_pos_left hX2 Real.pi_pos
  constructor <;> nlinarith

end WikiPhysics.FallingBody
