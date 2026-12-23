import WikiPhysics.Basic

/-!
# The accordion effect — string instability and the backward speed of traffic waves

* Experimental axiom: the "traffic constant", the propagation speed of the downstream front of
  stop-and-go waves against the traffic direction, c = 15 ± 5 km/h (Kerner & Rehborn 1996, as
  summarised by Treiber & Kesting).
* Within: in Newell's car-following picture (triangular fundamental diagram) a disturbance moves
  backwards one effective vehicle length l = 7 m per time gap T = 1.5 s: c = 3.6·l/T = 16.8 km/h,
  inside the bar. The inputs l and T are typical values, not fitted.
* Excluded: a disturbance that stays in place (c = 0) and one that moves backwards at the free
  speed of 30 m/s (108 km/h).
* Calculations (linearised optimal-velocity model ẍₙ = a[V(Δxₙ) − ẋₙ]): the follower's speed
  responds to the leader's through G(s) = aV′/(s² + as + aV′); for a = 1 s⁻¹, ω = 0.3 s⁻¹,
  |G|² = 0.64/0.5941 > 1 when V′ = 0.8 s⁻¹ (unstable: V′ > a/2) and |G|² = 0.16/0.1861 < 1 when
  V′ = 0.4 s⁻¹ (stable); and the general low-frequency criterion: |G(iω)|² > 1 for small ω exactly
  when a < 2V′.
-/

namespace WikiPhysics.AccordionEffect

axiom trafficConstant : ℝ
axiom kernerRehborn : (pm 15 5).mem trafficConstant

theorem newell_within_error_bar : (pm 15 5).mem (3.6 * 7 / 1.5 : ℝ) := by
  unfold pm Bar.mem; norm_num

theorem stationary_excluded : ¬ (pm 15 5).mem (0 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem free_speed_excluded : ¬ (pm 15 5).mem (108 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- |G(iω)|² = (aV′)² / ((aV′ − ω²)² + a²ω²). -/
noncomputable def gainSq (a v w : ℝ) : ℝ := (a * v) ^ 2 / ((a * v - w ^ 2) ^ 2 + a ^ 2 * w ^ 2)

theorem unstable_example : 1 < gainSq 1 0.8 0.3 := by
  unfold gainSq; rw [lt_div_iff₀ (by norm_num)]; norm_num

theorem stable_example : gainSq 1 0.4 0.3 < 1 := by
  unfold gainSq; rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- Denominator minus numerator: ω²(a² − 2aV′) + ω⁴; for small ω its sign is that of a − 2V′. -/
theorem criterion_algebra (a v w : ℝ) :
    ((a * v - w ^ 2) ^ 2 + a ^ 2 * w ^ 2) - (a * v) ^ 2 = w ^ 2 * (a ^ 2 - 2 * a * v) + w ^ 4 := by
  ring

end WikiPhysics.AccordionEffect
