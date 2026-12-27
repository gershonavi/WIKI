import WikiPhysics.Basic

/-!
# Inelastic collision (התנגשות לא אלסטית)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `solution_unique`: momentum conservation and `v₂ - v₁ = e (u₁ - u₂)` have exactly the solution
  given in the article;
* `energy_lost`: the kinetic energy lost is `½ μ (1 - e²)(u₁ - u₂)²`;
* `loss_frame_independent`: the loss is the same for an observer moving at any speed `w`;
* `stick_fraction`: for `e = 0` and a target at rest the lost fraction is `m₂/(m₁+m₂)`;
* `pendulum`: ballistic pendulum, `u = (m+M)/m · √(2gh)`;
* `bounce_time`, `bounce_distance`: the geometric series of the bouncing ball;
* `haff`: `T₀/(1+t/τ)²` solves `T' = -(2/τ) T₀^{-1/2} T^{3/2}`, written for `s = T₀^{1/2}/(1+t/τ)`, `T = s²`.

Numbers: the table for 2 kg on 3 kg, the pendulum example, table tennis and basketball rebounds,
the oblique bounce, excitation thresholds.

Experiment (one axiom):
* `V_FH` with `V_FH_bar`: the Franck–Hertz critical potential of mercury, 4.9 V, bar ±0.1 V
  (the accuracy stated in the 1914 paper, quoted from memory).
* `mercury_line_within_error_bar`: `hc/(λe)` for the 253.7 nm line lies inside the bar.

Not checked here: the velocity dependence of `e` and the historical statements.
-/

namespace WikiPhysics.InelasticCollision

noncomputable section

/-- Final velocities. -/
def v1 (m1 m2 u1 u2 r : ℝ) : ℝ := (m1 * u1 + m2 * u2) / (m1 + m2) - m2 / (m1 + m2) * r * (u1 - u2)
def v2 (m1 m2 u1 u2 r : ℝ) : ℝ := (m1 * u1 + m2 * u2) / (m1 + m2) + m1 / (m1 + m2) * r * (u1 - u2)

theorem solution_unique (m1 m2 u1 u2 r a b : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) :
    (m1 * a + m2 * b = m1 * u1 + m2 * u2 ∧ b - a = r * (u1 - u2)) ↔
      (a = v1 m1 m2 u1 u2 r ∧ b = v2 m1 m2 u1 u2 r) := by
  have hs : m1 + m2 ≠ 0 := by positivity
  constructor
  · rintro ⟨hp, hr⟩
    have ha : (m1 + m2) * a = m1 * u1 + m2 * u2 - m2 * (r * (u1 - u2)) := by
      linear_combination hp - m2 * hr
    have hb : (m1 + m2) * b = m1 * u1 + m2 * u2 + m1 * (r * (u1 - u2)) := by
      linear_combination hp + m1 * hr
    constructor
    · unfold v1
      apply mul_left_cancel₀ hs
      rw [ha]; field_simp
    · unfold v2
      apply mul_left_cancel₀ hs
      rw [hb]; field_simp
  · rintro ⟨rfl, rfl⟩
    unfold v1 v2
    constructor
    · field_simp; ring
    · field_simp; ring

def KE (m1 m2 a b : ℝ) : ℝ := 1 / 2 * m1 * a ^ 2 + 1 / 2 * m2 * b ^ 2

theorem energy_lost (m1 m2 u1 u2 r : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) :
    KE m1 m2 u1 u2 - KE m1 m2 (v1 m1 m2 u1 u2 r) (v2 m1 m2 u1 u2 r)
      = 1 / 2 * (m1 * m2 / (m1 + m2)) * (1 - r ^ 2) * (u1 - u2) ^ 2 := by
  have hs : m1 + m2 ≠ 0 := by positivity
  unfold KE v1 v2
  field_simp
  ring

theorem loss_frame_independent (m1 m2 u1 u2 a b w : ℝ)
    (hp : m1 * a + m2 * b = m1 * u1 + m2 * u2) :
    KE m1 m2 (u1 - w) (u2 - w) - KE m1 m2 (a - w) (b - w) = KE m1 m2 u1 u2 - KE m1 m2 a b := by
  unfold KE
  linear_combination w * hp

theorem stick_fraction (m1 m2 u : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) (hu : u ≠ 0) :
    (1 / 2 * (m1 * m2 / (m1 + m2)) * u ^ 2) / (1 / 2 * m1 * u ^ 2) = m2 / (m1 + m2) := by
  have hs : m1 + m2 ≠ 0 := by positivity
  have h3 := h1.ne'
  first | (field_simp; ring) | field_simp

theorem pendulum (m M g hh u V : ℝ) (hm : 0 < m) (hV : 0 ≤ V)
    (hp : m * u = (m + M) * V) (hE : V ^ 2 = 2 * g * hh) :
    u = (m + M) / m * Real.sqrt (2 * g * hh) := by
  rw [← hE, Real.sqrt_sq hV]
  have := hm.ne'
  field_simp
  linarith

theorem bounce_time (r t0 : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    t0 + 2 * t0 * ∑' k : ℕ, r * r ^ k = t0 * ((1 + r) / (1 - r)) := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
  have : 1 - r ≠ 0 := by linarith
  field_simp
  ring

theorem bounce_distance (r hh : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    hh + 2 * hh * ∑' k : ℕ, r ^ 2 * (r ^ 2) ^ k = hh * ((1 + r ^ 2) / (1 - r ^ 2)) := by
  have h2 : r ^ 2 < 1 := by nlinarith
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h2]
  have : 1 - r ^ 2 ≠ 0 := by linarith
  field_simp
  ring

/-- Haff's law: with `s = √T`, the equation `T' = -C T^{3/2}` reads `s' = -(C/2) s²`. -/
theorem haff (s0 τ t : ℝ) (hτ : 0 < τ) (hs : s0 ≠ 0) (ht : 0 ≤ t) :
    HasDerivAt (fun x => s0 / (1 + x / τ)) (-(1 / (s0 * τ)) * (s0 / (1 + t / τ)) ^ 2) t := by
  have hd : 1 + t / τ ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => 1 + x / τ) (1 / τ) t := by
    simpa using ((hasDerivAt_id t).div_const τ).const_add 1
  have h2 := (hasDerivAt_const t s0).div h1 hd
  refine h2.congr_deriv ?_
  have h3 := hτ.ne'
  have h4 : τ + t ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp

/-! ## Numbers -/

theorem table_half : v1 2 3 5 0 0.5 = 0.5 ∧ v2 2 3 5 0 0.5 = 3 := by
  unfold v1 v2; constructor <;> norm_num
theorem table_elastic : v1 2 3 5 0 1 = -1 ∧ v2 2 3 5 0 1 = 4 := by
  unfold v1 v2; constructor <;> norm_num
theorem table_stick : v1 2 3 5 0 0 = 2 ∧ v2 2 3 5 0 0 = 2 := by
  unfold v1 v2; constructor <;> norm_num
theorem table_energy : KE 2 3 5 0 = 25 ∧ KE 2 3 0.5 3 = 13.75 ∧ KE 2 3 (-1) 4 = 25 ∧ KE 2 3 2 2 = 10 := by
  unfold KE; norm_num
theorem moving_observer : KE 2 3 0 (-5) - KE 2 3 (-4.5) (-2) = 11.25 := by
  unfold KE; norm_num

theorem bullet : 198 < 201 * Real.sqrt (2 * 9.81 * 0.05) ∧ 201 * Real.sqrt (2 * 9.81 * 0.05) < 200 := by
  have a1 : 0.990 < Real.sqrt (2 * 9.81 * 0.05) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : Real.sqrt (2 * 9.81 * 0.05) < 0.991 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem table_tennis : 0.887 < Real.sqrt (24 / 30.5) ∧ Real.sqrt (26 / 30.5) < 0.924 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem basketball : 0.758 < Real.sqrt (1035 / 1800) ∧ Real.sqrt (1085 / 1800) < 0.777 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem ball_example : (1 + 0.8 : ℝ) / (1 - 0.8) = 9 ∧ 4.55 < (1 + 0.8 ^ 2 : ℝ) / (1 - 0.8 ^ 2) ∧
    (1 + 0.8 ^ 2 : ℝ) / (1 - 0.8 ^ 2) < 4.56 := by norm_num

theorem ball_time : 4.06 < 9 * Real.sqrt (2 * 1 / 9.81) ∧ 9 * Real.sqrt (2 * 1 / 9.81) < 4.07 := by
  have a1 : 0.4515 < Real.sqrt (2 * 1 / 9.81) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : Real.sqrt (2 * 1 / 9.81) < 0.4516 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem oblique_fraction : (1 / 2 + 1 / 2 * 0.6 ^ 2 : ℝ) = 0.68 := by norm_num

theorem electron_threshold : (10.2055 : ℝ) < 10.2 * (1 + 1 / 1836) ∧ (10.2 * (1 + 1 / 1836) : ℝ) < 10.2056 := by
  norm_num

/-! ## Franck–Hertz -/

/-- Critical potential of mercury vapour, volts. -/
axiom V_FH : ℝ
/-- 4.9 ± 0.1 V. -/
axiom V_FH_bar : (pm 4.9 0.1).mem V_FH

/-- Photon energy of the 253.7 nm mercury line, in electronvolts. -/
def mercuryLine : ℝ := WikiPhysics.h * WikiPhysics.c / (253.7e-9 * WikiPhysics.e)

theorem mercury_line_value : 4.88 < mercuryLine ∧ mercuryLine < 4.89 := by
  unfold mercuryLine WikiPhysics.h WikiPhysics.c WikiPhysics.e
  constructor <;> norm_num

theorem mercury_line_within_error_bar : (pm 4.9 0.1).mem mercuryLine := by
  obtain ⟨h1, h2⟩ := mercury_line_value
  constructor
  · show (4.9 - 0.1 : ℝ) ≤ mercuryLine; linarith
  · show mercuryLine ≤ (4.9 + 0.1 : ℝ); linarith

end

end WikiPhysics.InelasticCollision
