import WikiPhysics.Basic

/-!
# Action at a distance — the speed of gravity measured with GW170817

* Experimental axiom: from the gravitational-wave event GW170817 and the gamma-ray burst
  GRB 170817A (LIGO/Virgo, Fermi, INTEGRAL, ApJL 848, L13 (2017)), the fractional difference
  between the speed of gravity and the speed of light is bounded:
  −3·10⁻¹⁵ ≤ (v_g − c)/c ≤ +7·10⁻¹⁶.
* Within: general relativity, a local field theory in which gravity propagates at c, predicts
  0, which lies inside the bound.
* Excluded: any speed exceeding c by 10⁻¹⁵ or more, a fortiori Newtonian instantaneous action
  (which corresponds to (v_g − c)/c → ∞); and any speed below c by 10⁻¹⁴ or more.
* Calculations: light travel time over 40 Mpc, 40·10⁶·3.0857·10¹⁶/c ≈ 4.117·10¹⁵ s; the observed
  1.74 s delay divided by it is ≈ 4.2·10⁻¹⁶ — the scale of the bound.
-/

namespace WikiPhysics.ActionAtADistance

/-- The GW170817 bound on (v_g − c)/c. -/
def gw170817 : Bar := ⟨-3e-15, 7e-16⟩

axiom speedDiff : ℝ
axiom gw170817_bound : gw170817.mem speedDiff

theorem gr_within_error_bar : gw170817.mem 0 := by
  show (-3e-15 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 7e-16
  norm_num

theorem faster_excluded (x : ℝ) (hx : 1e-15 ≤ x) : ¬ gw170817.mem x := by
  rintro ⟨_, h⟩
  have h' : x ≤ 7e-16 := h
  linarith

theorem slower_excluded (x : ℝ) (hx : x ≤ -1e-14) : ¬ gw170817.mem x := by
  rintro ⟨h, _⟩
  have h' : -3e-15 ≤ x := h
  linarith

theorem travel_time : (4.117e15 : ℝ) ≤ 40e6 * 3.0857e16 / 299792458 ∧
    40e6 * 3.0857e16 / 299792458 ≤ (4.118e15 : ℝ) := by
  constructor
  · rw [le_div_iff₀ (by norm_num)]; norm_num
  · rw [div_le_iff₀ (by norm_num)]; norm_num

theorem delay_ratio : (1.74 : ℝ) / 4.118e15 < 4.3e-16 ∧ (4.2e-16 : ℝ) < 1.74 / 4.117e15 := by
  constructor
  · rw [div_lt_iff₀ (by norm_num)]; norm_num
  · rw [lt_div_iff₀ (by norm_num)]; norm_num

end WikiPhysics.ActionAtADistance
