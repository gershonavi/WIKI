import WikiPhysics.Basic

/-!
# Binocular disparity — depth from the difference between the two eyes' views

Small-angle vergence: an object at distance d is seen by the two eyes (separation I) under the
vergence angle θ(d) ≈ I/d. The horizontal disparity between objects at d and d + Δd is
δ = I/d − I/(d + Δd) = I Δd/(d(d + Δd)) ≈ I Δd/d². For a camera pair (focal length f in pixels,
baseline B) the pixel disparity is f B/Z.

* Experimental axiom: human stereoacuity threshold, with *our* bar 5–40 arcsec, which covers the
  range from good observers to typical clinical thresholds (not one measurement).
* `disparity_exact`: I/d − I/(d + Δd) = IΔd/(d(d + Δd)).
* `depth_step_1m`: at 1 m, with I = 0.063 m and every threshold in the bar, the smallest detectable
  depth step δ d²/I lies between 0.38 and 3.1 mm (δ in radians, 1 arcsec = π/648000).
* `stereo_range`: the distance beyond which depth relative to infinity is no longer seen, I/δ, lies
  between 320 m and 2600 m.
* `camera_disparity`: f = 1222.5 pixels, B = 0.20 m, Z = 5 m give 48.9 pixels, and a 0.25-pixel
  matching error gives a range error Z²Δd/(fB) between 2.5 and 2.6 cm.
-/

namespace WikiPhysics.BinocularDisparity

def barAcuity : Bar := ⟨5, 40⟩
axiom acuity : ℝ
axiom acuity_measured : barAcuity.mem acuity

theorem disparity_exact (I d Δ : ℝ) (hd : d ≠ 0) (hdd : d + Δ ≠ 0) :
    I / d - I / (d + Δ) = I * Δ / (d * (d + Δ)) := by
  field_simp; ring

theorem depth_step_1m (s : ℝ) (hs : barAcuity.mem s) :
    0.38e-3 < s * (Real.pi / 648000) * 1 ^ 2 / 0.063 ∧
    s * (Real.pi / 648000) * 1 ^ 2 / 0.063 < 3.1e-3 := by
  obtain ⟨h1, h2⟩ := hs
  norm_num [barAcuity] at h1 h2
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have e : s * (Real.pi / 648000) * 1 ^ 2 / 0.063 = s * Real.pi / 40824 := by ring
  have m1 : 5 * 3.141592 ≤ s * Real.pi := mul_le_mul h1 p1.le (by norm_num) (by linarith)
  have m2 : s * Real.pi ≤ 40 * 3.141593 := mul_le_mul h2 p2.le (by linarith) (by norm_num)
  rw [e]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem stereo_range (s : ℝ) (hs : barAcuity.mem s) :
    320 < 0.063 / (s * (Real.pi / 648000)) ∧ 0.063 / (s * (Real.pi / 648000)) < 2600 := by
  obtain ⟨h1, h2⟩ := hs
  norm_num [barAcuity] at h1 h2
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hpos : 0 < s * (Real.pi / 648000) := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem camera_disparity :
    (1222.5 : ℝ) * 0.20 / 5 = 48.9 ∧
    (0.025 : ℝ) < 5 ^ 2 * 0.25 / (1222.5 * 0.20) ∧ (5 : ℝ) ^ 2 * 0.25 / (1222.5 * 0.20) < 0.026 := by
  norm_num

end WikiPhysics.BinocularDisparity
