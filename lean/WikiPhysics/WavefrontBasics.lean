import WikiPhysics.Basic

/-!
# Wavefront — חזית גל

* No experimental axiom: geometry and worked numbers with given values.
* `sagitta_exact`: R² = ρ² + (R − s)² gives s = (ρ² + s²)/(2R). `sun_earth`: 135–136 m over the radius of the Earth.
* `huygens_snell`: the law of refraction from the two right triangles on the common hypotenuse.
* `thin_lens`: matching the edge advance ρ²/2 of the wavefronts gives 1/d_i = 1/f − 1/d_o.
* `eikonal_plane`: the phase of a tilted plane wave satisfies |∇S|² = n².
* `marechal`: with σ = λ/14 the approximate Strehl ratio exp(−(2πσ/λ)²) is at least 0.79.
-/

namespace WikiPhysics.WavefrontBasics

noncomputable section

theorem front_position (k w C x t : ℝ) (hk : k ≠ 0) (h : k * x - w * t = C) : x = (C + w * t) / k := by
  rw [eq_div_iff hk]; linarith

theorem sagitta_exact (R s r : ℝ) (hR : R ≠ 0) (h : R ^ 2 = r ^ 2 + (R - s) ^ 2) : s = (r ^ 2 + s ^ 2) / (2 * R) := by
  rw [eq_div_iff (by simpa using hR)]; nlinarith

theorem sun_earth : (135 : ℝ) < 6.371e6 ^ 2 / (2 * 1.496e11) ∧ 6.371e6 ^ 2 / (2 * 1.496e11) < (136 : ℝ) := by
  constructor <;> norm_num

theorem room_lamp : (0.05 : ℝ) ^ 2 / (2 * 5) = 0.00025 := by norm_num

theorem huygens_snell (AC v1 v2 t s1 s2 : ℝ) (hA : 0 < AC) (ht : 0 < t) (h1 : v1 * t = AC * s1) (h2 : v2 * t = AC * s2) :
    v2 * s1 = v1 * s2 := by
  have h : AC * t * (v2 * s1 - v1 * s2) = 0 := by linear_combination (-(v2 * t)) * h1 + (v1 * t) * h2
  have hne : AC * t ≠ 0 := (mul_pos hA ht).ne'
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd h' hne
  · linarith

theorem water_angle : |(0.7071 / 1.333 : ℝ) - 0.530| < 0.001 ∧ |(500 / 1.333 : ℝ) - 375| < 0.2 := by
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem thin_lens (r f d_o d_i : ℝ) (hr : r ≠ 0) (h : r ^ 2 / 2 * (1 / d_i) = r ^ 2 / 2 * (1 / f) - r ^ 2 / 2 * (1 / d_o)) :
    1 / d_i = 1 / f - 1 / d_o := by
  have hr2 : r ^ 2 / 2 ≠ 0 := by positivity
  have h' : r ^ 2 / 2 * (1 / d_i) = r ^ 2 / 2 * (1 / f - 1 / d_o) := by rw [h]; ring
  exact mul_left_cancel₀ hr2 h'

theorem lens_example : (1 : ℝ) / 20 - 1 / 30 = 1 / 60 := by norm_num

theorem eikonal_plane (n t : ℝ) : (n * Real.cos t) ^ 2 + (n * Real.sin t) ^ 2 = n ^ 2 := by
  have h := Real.sin_sq_add_cos_sq t
  linear_combination n ^ 2 * h

theorem marechal : (0.79 : ℝ) < Real.exp (-(2 * Real.pi / 14) ^ 2) := by
  have h1 := Real.pi_lt_d2
  have h0 := Real.pi_pos
  have h2 := Real.add_one_le_exp (-(2 * Real.pi / 14) ^ 2)
  have h3 : (2 * Real.pi / 14) ^ 2 < 0.205 := by nlinarith
  linarith

theorem shack_hartmann : (10 : ℝ) / 5000 = 0.002 ∧ (0.002 : ℝ) * 150 = 0.3 ∧ (8 / 0.1 : ℝ) ^ 2 = 6400 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem shallow_water (g h : ℝ) (hg : 0 ≤ g) (hh : 0 ≤ h) : Real.sqrt (g * (4 * h)) = 2 * Real.sqrt (g * h) := by
  rw [show g * (4 * h) = 2 ^ 2 * (g * h) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem phased_array (l d s : ℝ) (hl : l ≠ 0) (hd : d = l / 2) (h : 2 * Real.pi / l * d * s = Real.pi / 2) : s = 1 / 2 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : 2 * Real.pi / l * (l / 2) * s = Real.pi * s := by
    have : 2 * Real.pi / l * (l / 2) = Real.pi := by
      rw [div_mul_div_comm, div_eq_iff (by simpa using hl)]; ring
    rw [this]
  rw [hd, e] at h
  have h2 : Real.pi * s = Real.pi * (1 / 2) := by rw [h]; ring
  exact mul_left_cancel₀ hp h2

theorem sound : |(343 / 440 : ℝ) - 0.78| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem mach_two : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six

end

end WikiPhysics.WavefrontBasics
