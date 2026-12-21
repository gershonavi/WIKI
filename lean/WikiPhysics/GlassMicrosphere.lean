import WikiPhysics.Basic

/-!
# Glass microspheres — size standards, hollow shells, and small-sphere optics

* Experimental axiom: NIST SRM 1017b (solid soda-lime glass beads, 100–400 μm) certifies that
  50.6 ± 0.7 % of the bead mass is in beads finer than 188 μm (SEM image analysis of more than
  9000 spheres, expanded uncertainty at 95 %).
* Within (honest note: a weak, smoothness-type check): linear interpolation between the
  neighbouring certified points, 48.7 % at 184 μm and 52.3 % at 192 μm, gives 50.5 %.
* Excluded: the best least-squares log-normal fit to the whole certified table, which gives
  48.66 % at 188 μm (the value of the normal CDF was computed outside Lean; it is entered here
  as a number), and a uniform distribution of sizes on [100, 400] μm (29.3 %).
* Calculations: wall thickness of a hollow sphere from its true density; Zoelly buckling
  pressure of a thin glass shell (with √ bounds); hydrostatic pressure at the bottom of the
  Challenger Deep; density of a syntactic foam; focal length of a ball lens; free spectral range
  of whispering-gallery modes (with π bounds); Stokes rise speed and Reynolds numbers.
-/

namespace WikiPhysics.GlassMicrosphere

axiom finer188 : ℝ
axiom nist_srm1017b : (pm 50.6 0.7).mem finer188

theorem interpolation_within_error_bar : (pm 50.6 0.7).mem (((48.7 : ℝ) + 52.3) / 2) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem lognormal_fit_excluded : ¬ (pm 50.6 0.7).mem (48.66 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem uniform_excluded : ¬ (pm 50.6 0.7).mem (((188 : ℝ) - 100) / (400 - 100) * 100) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Hollow sphere of true density 0.125 g/cm³ from glass of 2.54: 1 − (rᵢ/r)³ = 0.125/2.54,
so rᵢ/r ≈ 0.9833 and t/r ≈ 0.0167. -/
theorem k1_wall :
    |(1 : ℝ) - 0.9833 ^ 3 - 0.125 / 2.54| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem k46_wall :
    |(1 : ℝ) - 0.93558 ^ 3 - 0.46 / 2.54| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

lemma sqrt_between {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ^ 2 < x) (h2 : x < b ^ 2) :
    a < Real.sqrt x ∧ Real.sqrt x < b := by
  constructor
  · have := Real.sqrt_lt_sqrt (sq_nonneg a) h1
    rwa [Real.sqrt_sq ha] at this
  · have := Real.sqrt_lt_sqrt (by nlinarith [Real.sqrt_nonneg x, sq_nonneg a]) h2
    rwa [Real.sqrt_sq hb] at this

/-- Zoelly: p = 2E/√(3(1−ν²)) · (t/r)², E = 70 GPa, ν = 0.22, t/r = 0.06437 → 343 MPa. -/
theorem zoelly_k46 :
    (340e6 : ℝ) < 2 * 70e9 / Real.sqrt (3 * (1 - 0.22 ^ 2)) * 0.06437 ^ 2 ∧
      2 * 70e9 / Real.sqrt (3 * (1 - 0.22 ^ 2)) * 0.06437 ^ 2 < (346e6 : ℝ) := by
  obtain ⟨h1, h2⟩ := sqrt_between (x := 3 * (1 - 0.22 ^ 2)) (a := 1.6896) (b := 1.6897)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs : 0 < Real.sqrt (3 * (1 - 0.22 ^ 2)) := by linarith
  rw [div_mul_eq_mul_div]
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

theorem challenger_deep_pressure :
    (110e6 : ℝ) < 1025 * 9.81 * 10994 ∧ (1025 : ℝ) * 9.81 * 10994 < 111e6 := by
  constructor <;> norm_num

theorem syntactic_foam_density : (0.6 : ℝ) * 0.38 + 0.4 * 1.15 = 0.688 := by norm_num

/-- Paraxial ball lens, focal length from the centre f = n r / (2(n − 1)). -/
theorem ball_lens : (1.5 : ℝ) / (2 * (1.5 - 1)) = 1.5 ∧ (2 : ℝ) / (2 * (2 - 1)) = 1 := by
  constructor <;> norm_num

/-- Whispering-gallery free spectral range λ²/(π n D), λ = 1.55 μm, n = 1.45, D = 100 μm. -/
theorem wgm_fsr :
    (5.2e-9 : ℝ) < (1.55e-6) ^ 2 / (Real.pi * 1.45 * 100e-6) ∧
      (1.55e-6 : ℝ) ^ 2 / (Real.pi * 1.45 * 100e-6) < 5.3e-9 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hp : 0 < Real.pi * 1.45 * 100e-6 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Stokes rise of a 65 μm hollow sphere (0.125 g/cm³) in water, and its Reynolds number. -/
theorem stokes_rise :
    (2.0e-3 : ℝ) < 2 * (1000 - 125) * 9.81 * (32.5e-6) ^ 2 / (9 * 1e-3) ∧
      (2 : ℝ) * (1000 - 125) * 9.81 * (32.5e-6) ^ 2 / (9 * 1e-3) < 2.1e-3 ∧
      (1000 : ℝ) * 2.1e-3 * 65e-6 / 1e-3 < 0.5 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- A solid 188 μm bead of SRM 1017b (2.47 g/cm³): Stokes speed and Re > 1. -/
theorem stokes_fails_for_solid_bead :
    (1 : ℝ) < 1000 * (2 * (2470 - 1000) * 9.81 * (94e-6) ^ 2 / (9 * 1e-3)) * 188e-6 / 1e-3 := by
  norm_num

end WikiPhysics.GlassMicrosphere
