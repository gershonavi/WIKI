import WikiPhysics.Basic

/-!
# Relativity of simultaneity — יחסיות הבו-זמניות

**No experimental axiom.** The article is kinematics; the file checks its derivations and numbers.

* `simultaneous_shift`: with `Δt = 0`, the Lorentz transformation gives `Δt' = −γ v Δx/c²`;
* `train_light`: for a train of rest length `L` seen from the platform (length `L/γ`), the light
  from a midpoint flash reaches the rear and the front at times differing by
  `(L/(2γ))(1/(c−v) − 1/(c+v)) = γ v L/c²` (using `γ²(c² − v²) = c²`);
* `interval_invariant`: `c²Δt'² − Δx'² = c²Δt² − Δx²` when `γ²(1 − v²/c²) = 1`;
* `spacelike_reorder`: if `|Δx| > c Δt ≥ 0`, the velocity `v = c²Δt/Δx` satisfies `|v| < c`
  and makes the two events simultaneous;
* `timelike_order`: if `c Δt > |Δx|` and `|v| < c`, then `Δt − vΔx/c² > 0`: the order of
  timelike-separated events never reverses;
* numbers: `gamma_06` (γ = 1.25 at v = 0.6c), `example_06` (Δt' = −0.75 s for Δx = 1 light-second),
  `train_everyday` (30 m/s, 300 m: vL/c² ∈ (1.001, 1.002)·10⁻¹³ s),
  `andromeda` (1.4 m/s over 2.5·10⁶ light-years: vΔx/c² ∈ (4.26, 4.27) days),
  `sagnac` (2ωπR²/c² for the equator ∈ (207.3, 207.5) ns).
-/

namespace WikiPhysics.RelativityOfSimultaneity

open Real

theorem simultaneous_shift (γ v dx cc : ℝ) : γ * (0 - v * dx / cc ^ 2) = -(γ * v * dx / cc ^ 2) := by
  ring

theorem train_light (L γ v cc : ℝ) (hγ : γ ≠ 0) (hc : cc ≠ 0) (h1 : cc - v ≠ 0) (h2 : cc + v ≠ 0)
    (hg : γ ^ 2 * (cc ^ 2 - v ^ 2) = cc ^ 2) :
    L / (2 * γ) * (1 / (cc - v) - 1 / (cc + v)) = γ * v * L / cc ^ 2 := by
  have h3 : cc ^ 2 - v ^ 2 ≠ 0 := by
    have : cc ^ 2 - v ^ 2 = (cc - v) * (cc + v) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  have key : 1 / (cc - v) - 1 / (cc + v) = 2 * v / (cc ^ 2 - v ^ 2) := by
    rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
    ring
  rw [key]
  have hinv : 1 / (cc ^ 2 - v ^ 2) = γ ^ 2 / cc ^ 2 := by
    rw [div_eq_div_iff h3 (pow_ne_zero 2 hc)]
    linarith
  calc L / (2 * γ) * (2 * v / (cc ^ 2 - v ^ 2)) = L * v / γ * (1 / (cc ^ 2 - v ^ 2)) := by
        first | (field_simp; ring) | field_simp
    _ = L * v / γ * (γ ^ 2 / cc ^ 2) := by rw [hinv]
    _ = γ * v * L / cc ^ 2 := by first | (field_simp; ring) | field_simp

theorem interval_invariant (γ v dt dx cc : ℝ) (hc : cc ≠ 0) (hg : γ ^ 2 * (1 - v ^ 2 / cc ^ 2) = 1) :
    cc ^ 2 * (γ * (dt - v * dx / cc ^ 2)) ^ 2 - (γ * (dx - v * dt)) ^ 2 = cc ^ 2 * dt ^ 2 - dx ^ 2 := by
  have e : cc ^ 2 * (γ * (dt - v * dx / cc ^ 2)) ^ 2 - (γ * (dx - v * dt)) ^ 2
      = γ ^ 2 * (1 - v ^ 2 / cc ^ 2) * (cc ^ 2 * dt ^ 2 - dx ^ 2) := by
    first | (field_simp; ring) | field_simp
  rw [e, hg, one_mul]

theorem spacelike_reorder (dt dx cc : ℝ) (hc : 0 < cc) (hdt : 0 ≤ dt) (hx : cc * dt < |dx|) :
    |cc ^ 2 * dt / dx| < cc ∧ dt - (cc ^ 2 * dt / dx) * dx / cc ^ 2 = 0 := by
  have hc0 : cc ≠ 0 := hc.ne'
  have hdx : dx ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hx; nlinarith [mul_nonneg hc.le hdt]
  have hpos : 0 < |dx| := abs_pos.mpr hdx
  constructor
  · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ cc ^ 2 * dt), div_lt_iff₀ hpos]
    nlinarith
  · first | (field_simp; ring) | field_simp

theorem timelike_order (dt dx v cc : ℝ) (hc : 0 < cc) (hx : |dx| < cc * dt) (hv : |v| < cc) :
    0 < dt - v * dx / cc ^ 2 := by
  have hvx : |v * dx| < cc * (cc * dt) := by
    rw [abs_mul]
    have h0 : 0 ≤ |dx| := abs_nonneg dx
    calc |v| * |dx| ≤ |v| * (cc * dt) := mul_le_mul_of_nonneg_left hx.le (abs_nonneg v)
      _ < cc * (cc * dt) := by
        have : 0 < cc * dt := lt_of_le_of_lt h0 hx
        exact mul_lt_mul_of_pos_right hv this
  have h1 : v * dx < cc ^ 2 * dt := by
    have := le_abs_self (v * dx)
    nlinarith
  have hc2 : 0 < cc ^ 2 := by positivity
  rw [sub_pos, div_lt_iff₀ hc2]
  linarith

theorem gamma_06 : 1 / Real.sqrt (1 - 0.6 ^ 2) = (1.25 : ℝ) := by
  have h : Real.sqrt (1 - 0.6 ^ 2) = 0.8 := by
    rw [show (1 : ℝ) - 0.6 ^ 2 = 0.8 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h]
  norm_num

theorem example_06 : -((1.25 : ℝ) * 0.6 * 1) = -0.75 := by norm_num

theorem train_everyday : (1.001e-13 : ℝ) < 30 * 300 / c ^ 2 ∧ 30 * 300 / c ^ 2 < 1.002e-13 := by
  unfold c
  norm_num

/-- light-year in metres (Julian year). -/
def ly : ℝ := 299792458 * 31557600

theorem andromeda : (4.26 : ℝ) < 1.4 * (2.5e6 * ly) / c ^ 2 / 86400 ∧
    1.4 * (2.5e6 * ly) / c ^ 2 / 86400 < 4.27 := by
  unfold ly c
  norm_num

theorem sagnac : (207.3e-9 : ℝ) < 2 * 7.2921150e-5 * (π * 6.378137e6 ^ 2) / c ^ 2 ∧
    2 * 7.2921150e-5 * (π * 6.378137e6 ^ 2) / c ^ 2 < 207.5e-9 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold c
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.RelativityOfSimultaneity
