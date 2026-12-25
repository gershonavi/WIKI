import WikiPhysics.Basic

/-!
# Binaural recording — interaural time difference and cross-talk cancellation

Spherical head of radius r = 8.75 cm, speed of sound c = 343 m/s. For a distant source at azimuth θ
the extra path to the far ear is r(θ + sin θ) (straight segment plus an arc around the head,
Woodworth's formula).

* Experimental axiom: the largest (high-frequency) interaural time difference measured on adult
  heads, with *our* bar 0.60–0.70 ms, which stands for the spread between heads and studies rather
  than a single measurement's error.
* `itd_within_error_bar`: Woodworth's value at θ = 90°, (r/c)(π/2 + 1) ≈ 0.656 ms, lies in it.
* `itd_no_head_excluded`: the straight-line estimate 2r/c ≈ 0.510 ms (no head) lies outside it.
* `itd_30`: for loudspeakers at ±30°, (r/c)(π/6 + 1/2) lies between 0.260 and 0.262 ms.
* `crosstalk_inverse`: for the symmetric 2×2 transfer matrix [[a, b], [b, a]] (ipsilateral a,
  contralateral b) with a² ≠ b², the matrix (1/(a² − b²))[[a, −b], [−b, a]] is its inverse.
* `crosstalk_boost`: with a cross-talk gain g = 0.9 the cancellation filter has gain
  1/(1 − g²) = 1/0.19 ≈ 5.26 (14.4 dB) at its peaks.
-/

namespace WikiPhysics.BinauralRecording

def rHead : ℝ := 0.0875
def cSound : ℝ := 343

def barITD : Bar := ⟨0.60e-3, 0.70e-3⟩
axiom ITDmax : ℝ
axiom ITDmax_measured : barITD.mem ITDmax

theorem itd_within_error_bar : barITD.mem (rHead / cSound * (Real.pi / 2 + 1)) := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  unfold rHead cSound
  refine ⟨?_, ?_⟩
  · show (0.60e-3 : ℝ) ≤ 0.0875 / 343 * (Real.pi / 2 + 1); nlinarith
  · show 0.0875 / 343 * (Real.pi / 2 + 1) ≤ (0.70e-3 : ℝ); nlinarith

theorem itd_no_head_excluded : ¬ barITD.mem (2 * rHead / cSound) := by
  rintro ⟨h, -⟩
  unfold rHead cSound at h
  norm_num [barITD] at h

theorem itd_30 :
    (0.260e-3 : ℝ) < rHead / cSound * (Real.pi / 6 + 1 / 2) ∧
    rHead / cSound * (Real.pi / 6 + 1 / 2) < (0.262e-3 : ℝ) := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  unfold rHead cSound
  constructor <;> nlinarith

theorem crosstalk_inverse (a b : ℝ) (h : a ^ 2 - b ^ 2 ≠ 0) :
    a * (a / (a ^ 2 - b ^ 2)) + b * (-b / (a ^ 2 - b ^ 2)) = 1 ∧
    a * (-b / (a ^ 2 - b ^ 2)) + b * (a / (a ^ 2 - b ^ 2)) = 0 := by
  constructor
  · have e1 : a * (a / (a ^ 2 - b ^ 2)) + b * (-b / (a ^ 2 - b ^ 2)) =
        (a ^ 2 - b ^ 2) / (a ^ 2 - b ^ 2) := by ring
    rw [e1, div_self h]
  · ring

theorem crosstalk_boost : (5.26 : ℝ) < 1 / (1 - 0.9 ^ 2) ∧ (1 : ℝ) / (1 - 0.9 ^ 2) < 5.27 := by
  norm_num

end WikiPhysics.BinauralRecording
