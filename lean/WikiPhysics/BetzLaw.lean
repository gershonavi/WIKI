import WikiPhysics.Basic

/-!
# Betz's law — the actuator-disk limit 16/27

With the far-wake speed ratio x = v₂/v₁, the power coefficient of an ideal actuator disk is
C_P(x) = ½(1 + x − x² − x³) = ½(1 + x)²(1 − x). In terms of the axial induction factor a
(disk speed v₁(1 − a)) it is C_P = 4a(1 − a)².

* `cp_le_betz`: for every x ≥ 0, C_P(x) ≤ 16/27, because 32/27 − (1 + x)²(1 − x) =
  (x − 1/3)²(x + 5/3).
* `cp_at_third`: C_P(1/3) = 16/27.
* `cp_induction_le_betz`: 4a(1 − a)² ≤ 16/27 for 0 ≤ a ≤ 4/3, because
  16/27 − 4a(1 − a)² = 4(a − 1/3)²(4/3 − a).
* `areas_at_betz`: with v = 2v₁/3 at the disk and v₂ = v₁/3, continuity gives A₁ = (2/3)S and
  A₂ = 2S.
* `example_power`: a rotor of diameter 120 m in a 10 m/s wind (ρ = 1.225 kg/m³) has 6.92–6.93 MW
  of wind power through its disk and a Betz limit of 4.10–4.11 MW.
* `two_disks`: a second ideal disk in the far wake of the first (area 2S, wind v₁/3) raises the total
  to 16/27 · 29/27 = 464/729 ≈ 0.6365 of the wind power through S, above 16/27 but below 2/3.
* Experimental axiom: the peak power coefficient of a modern large turbine, C_P ∈ [0.45, 0.50]
  (the range quoted in the article). This is a range for a class of machines, not one measurement.
  `measured_below_betz` shows it is below the limit, and `measured_fraction` that it is 75–85 % of
  the limit. This is a consistency check of an upper bound, not a prediction of the measured value.
-/

namespace WikiPhysics.BetzLaw

noncomputable def cp (x : ℝ) : ℝ := (1 + x - x ^ 2 - x ^ 3) / 2

theorem cp_le_betz (x : ℝ) (hx : 0 ≤ x) : cp x ≤ 16 / 27 := by
  unfold cp
  have key : (32 : ℝ) / 27 - (1 + x - x ^ 2 - x ^ 3) = (x - 1 / 3) ^ 2 * (x + 5 / 3) := by ring
  have h : 0 ≤ (x - 1 / 3) ^ 2 * (x + 5 / 3) := by positivity
  linarith

theorem cp_at_third : cp (1 / 3) = 16 / 27 := by unfold cp; norm_num

theorem cp_induction_le_betz (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 4 / 3) :
    4 * a * (1 - a) ^ 2 ≤ 16 / 27 := by
  have key : (16 : ℝ) / 27 - 4 * a * (1 - a) ^ 2 = 4 * (a - 1 / 3) ^ 2 * (4 / 3 - a) := by ring
  have h : 0 ≤ 4 * (a - 1 / 3) ^ 2 * (4 / 3 - a) := by
    have : 0 ≤ 4 / 3 - a := by linarith
    positivity
  linarith

theorem areas_at_betz (S v1 : ℝ) (hv : 0 < v1) :
    S * (2 * v1 / 3) / v1 = 2 / 3 * S ∧ S * (2 * v1 / 3) / (v1 / 3) = 2 * S := by
  constructor <;> field_simp <;> ring

theorem example_power :
    (6.92e6 : ℝ) < 1 / 2 * 1.225 * (Real.pi * 60 ^ 2) * 10 ^ 3 ∧
    1 / 2 * 1.225 * (Real.pi * 60 ^ 2) * 10 ^ 3 < (6.93e6 : ℝ) ∧
    (4.10e6 : ℝ) < 16 / 27 * (1 / 2 * 1.225 * (Real.pi * 60 ^ 2) * 10 ^ 3) ∧
    16 / 27 * (1 / 2 * 1.225 * (Real.pi * 60 ^ 2) * 10 ^ 3) < (4.11e6 : ℝ) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem two_disks :
    (16 : ℝ) / 27 * (1 + 2 * (1 / 3) ^ 3) = 464 / 729 ∧
    (16 : ℝ) / 27 < 464 / 729 ∧ (464 : ℝ) / 729 < 2 / 3 := by
  norm_num

def barCPpeak : Bar := ⟨0.45, 0.50⟩
axiom CPpeak : ℝ
axiom CPpeak_measured : barCPpeak.mem CPpeak

theorem measured_below_betz (c : ℝ) (hc : barCPpeak.mem c) : c < 16 / 27 := by
  obtain ⟨_, h2⟩ := hc
  norm_num [barCPpeak] at h2
  linarith

theorem measured_fraction (c : ℝ) (hc : barCPpeak.mem c) :
    (0.75 : ℝ) < c / (16 / 27) ∧ c / (16 / 27) < (0.85 : ℝ) := by
  obtain ⟨h1, h2⟩ := hc
  norm_num [barCPpeak] at h1 h2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

end WikiPhysics.BetzLaw
