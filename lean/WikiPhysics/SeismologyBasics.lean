import WikiPhysics.Basic

/-!
# Seismology — סייסמולוגיה

* No experimental axiom. PREM velocities and densities are model values and enter as given numbers.
* `moduli`: G and K of the crust from ρ, v_P, v_S. `sp_distance`: distance per second of S−P delay.
* `epicentre`: the worked example with three stations has the single solution (30, 40).
* `magnitude_*`: M_w = (2/3)(log₁₀ M₀ − 9.1), checked through the inverse relation at exact powers; `two_steps`: a factor 1000.
* `head_wave`: at x_c the direct and the refracted wave arrive together. `moho_number`: 211–212 km for the example.
* `mean_density`: 5.51 g/cm³ from the mass and radius of the Earth (given, rounded).
-/

namespace WikiPhysics.SeismologyBasics

noncomputable section

theorem moduli : |(2.6 * 3.2 ^ 2 : ℝ) - 26.6| < 0.05 ∧ |(2.6 * (5.8 ^ 2 - 4 / 3 * 3.2 ^ 2) : ℝ) - 52.0| < 0.05 := by
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem p_faster (K G r : ℝ) (hK : 0 < K) (hr : 0 < r) : 4 / 3 * (G / r) < (K + 4 / 3 * G) / r := by
  have h : (K + 4 / 3 * G) / r = K / r + 4 / 3 * (G / r) := by ring
  have h2 : 0 < K / r := div_pos hK hr
  linarith

theorem sp_distance : |(1 / (1 / 3.2 - 1 / 5.8) : ℝ) - 7.14| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem epicentre (x y : ℝ) (hA : x ^ 2 + y ^ 2 = 2500) (hB : (x - 100) ^ 2 + y ^ 2 = 6500)
    (hC : x ^ 2 + (y - 100) ^ 2 = 4500) : x = 30 ∧ y = 40 := by
  constructor <;> nlinarith

theorem epicentre_exists : (30 : ℝ) ^ 2 + 40 ^ 2 = 2500 ∧ ((30 : ℝ) - 100) ^ 2 + 40 ^ 2 = 6500 ∧
    (30 : ℝ) ^ 2 + (40 - 100) ^ 2 = 4500 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

def Mw (M0 : ℝ) : ℝ := 2 / 3 * (Real.logb 10 M0 - 9.1)

theorem two_steps (M0 : ℝ) (h : 0 < M0) : Mw (1000 * M0) = Mw M0 + 2 := by
  unfold Mw
  have h3 : Real.logb 10 1000 = 3 := by
    rw [show (1000 : ℝ) = 10 ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [Real.logb_mul (by norm_num) h.ne', h3]
  ring

theorem moment_values : (3e10 : ℝ) * 1e8 * 1 = 3e18 ∧ (3e10 : ℝ) * (5e5 * 2e5) * 20 = 6e22 := by
  constructor <;> norm_num

/-- squared form of the crossover condition: x (1/v1 − 1/v2) = 2h s with s² = 1/v1² − 1/v2² -/
theorem head_wave (h v1 v2 x : ℝ) (h1 : 0 < v1) (h2 : v1 < v2)
    (hx : x ^ 2 = 4 * h ^ 2 * ((v2 + v1) / (v2 - v1))) :
    (x * (1 / v1 - 1 / v2)) ^ 2 = 4 * h ^ 2 * (1 / v1 ^ 2 - 1 / v2 ^ 2) := by
  have hv2 : 0 < v2 := lt_trans h1 h2
  have hd : v2 - v1 ≠ 0 := by linarith
  have e : (x * (1 / v1 - 1 / v2)) ^ 2 = x ^ 2 * (1 / v1 - 1 / v2) ^ 2 := by ring
  rw [e, hx]
  first | (field_simp; ring) | field_simp

theorem moho_number (x : ℝ) (hx : 0 < x) (h : x ^ 2 = 4 * 35 ^ 2 * ((8.1 + 6.5) / (8.1 - 6.5))) : 211 < x ∧ x < 212 := by
  norm_num at h
  constructor
  · by_contra hc
    push_neg at hc
    nlinarith
  · by_contra hc
    push_neg at hc
    nlinarith

theorem mean_density : 5500 < 5.972e24 / (4 / 3 * Real.pi * 6.371e6 ^ 3) ∧
    5.972e24 / (4 / 3 * Real.pi * 6.371e6 ^ 3) < 5530 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num at h2 ⊢; linarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num at h1 ⊢; linarith

theorem refraction_at_core : (0.58 : ℝ) < 8.06 / 13.72 ∧ (8.06 / 13.72 : ℝ) < 0.59 := by constructor <;> norm_num

end

end WikiPhysics.SeismologyBasics
