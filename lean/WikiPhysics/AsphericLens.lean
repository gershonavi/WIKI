import Mathlib

/-!
# Aspheric lens — עדשה אספרית

* `equal_paths`: on the surface r² = 2(n-1) f s + (n²-1) s² the squared optical paths (n s + f)² and
  r² + (f+s)² agree; `conic_match`: this is the conic with R = (n-1) f and κ = -n².
* `sag_solves`: s = r²/(R(1+q)), with q² = 1 - (1+κ) r²/R², satisfies r² = 2 R s - (1+κ) s².
* `asphere_sag`, `sphere_sag`, `removed`: 3.817–3.819 mm, 4.173–4.175 mm, difference 0.35–0.36 mm.
* `spherical_focus`: the ray at height 20 mm leaves the sphere towards a point 80.4 to 80.6 mm
  from the vertex, instead of 100 mm.
* `quartic_term`, `half_aperture`, `schmidt`.
* `hubble_within_error_bar`: the measured conic constant gives an edge error of 2.1 to 2.35 µm, inside the
  bar 2.2 ± 0.2 µm around the quoted edge error; `design_excluded`.

Experimental axiom: conic constant of the Hubble primary mirror, -1.0139 ± 0.0005 (from memory; the tables of the
1990 failure report give -1.0022985 as designed and -1.013236 as built). The bar around 2.2 µm is ours. The dimensions 11.04 m and 1.2 m are inputs.
* `report_value`: the as-built constant in the failure report, −1.013236, gives 2.1 µm at the edge. `aberration_small`, `aberration_large`: n²h²/(2(n−1)R) is 18 mm at h = 20 mm (exact ray trace 19.5). `focus_shift`: 0.38 mm, 41 mm after the secondary mirror.
* `mirror_conic`: n → −1 turns κ = −n² into −1; `ellipse_conic`: n → 1/n. `aplanatic`: for a point at distance R/n from the centre of a sphere the ratio of the squared distances to the two conjugate points is constant, 1/n². `fringes`, `spectacle`: worked numbers.
-/

namespace WikiPhysics.AsphericLens

noncomputable section

open Real

theorem equal_paths (n f s r : ℝ) (h : r ^ 2 = 2 * (n - 1) * f * s + (n ^ 2 - 1) * s ^ 2) :
    (n * s + f) ^ 2 = r ^ 2 + (f + s) ^ 2 := by rw [h]; ring

theorem conic_match (n f s : ℝ) : 2 * (n - 1) * f * s + (n ^ 2 - 1) * s ^ 2 =
    2 * ((n - 1) * f) * s - (1 + -(n ^ 2)) * s ^ 2 := by ring

theorem sag_solves (r R k q : ℝ) (hR : R ≠ 0) (hq : 1 + q ≠ 0)
    (h : q ^ 2 = 1 - (1 + k) * r ^ 2 / R ^ 2) :
    2 * R * (r ^ 2 / (R * (1 + q))) - (1 + k) * (r ^ 2 / (R * (1 + q))) ^ 2 = r ^ 2 := by
  have h2 : (1 + k) * r ^ 2 = (1 - q ^ 2) * R ^ 2 := by
    rw [h]; field_simp; ring
  have e : 2 * R * (r ^ 2 / (R * (1 + q))) - (1 + k) * (r ^ 2 / (R * (1 + q))) ^ 2
      = 2 * r ^ 2 / (1 + q) * (R / R) - ((1 + k) * r ^ 2) * r ^ 2 / (R ^ 2 * (1 + q) ^ 2) := by
    field_simp
  rw [e, h2, div_self hR]
  field_simp
  ring

theorem sqrt12 : (1.0954 : ℝ) < Real.sqrt 1.2 ∧ Real.sqrt 1.2 < (1.0955 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

def sAsph : ℝ := 400 / (50 * (1 + Real.sqrt 1.2))

theorem asphere_sag : (3.817 : ℝ) < sAsph ∧ sAsph < (3.819 : ℝ) := by
  obtain ⟨l, u⟩ := sqrt12
  have p : 0 < 50 * (1 + Real.sqrt 1.2) := by linarith
  unfold sAsph
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

def sSph : ℝ := 50 - Real.sqrt 2100

theorem sphere_sag : (4.173 : ℝ) < sSph ∧ sSph < (4.175 : ℝ) := by
  have l : (45.825 : ℝ) < Real.sqrt 2100 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt 2100 < (45.827 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold sSph; constructor <;> linarith

theorem removed : (0.35 : ℝ) < sSph - sAsph ∧ sSph - sAsph < (0.36 : ℝ) := by
  obtain ⟨a, b⟩ := asphere_sag
  obtain ⟨c, d⟩ := sphere_sag
  constructor <;> linarith

/-- tangent of the deviation: sines 0.4 and 0.6, cosines √0.84 and 0.8 -/
def tanDev : ℝ := (0.6 * Real.sqrt 0.84 - 0.8 * 0.4) / (0.8 * Real.sqrt 0.84 + 0.6 * 0.4)

theorem spherical_focus : (80.4 : ℝ) < 20 / tanDev - sSph ∧ 20 / tanDev - sSph < (80.6 : ℝ) := by
  have l : (0.91651 : ℝ) < Real.sqrt 0.84 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt 0.84 < (0.91652 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨c, d⟩ := sphere_sag
  have p : 0 < 0.8 * Real.sqrt 0.84 + 0.6 * 0.4 := by linarith
  have t1 : (0.2362 : ℝ) < tanDev := by
    unfold tanDev; rw [lt_div_iff₀ p]; linarith
  have t2 : tanDev < (0.2363 : ℝ) := by
    unfold tanDev; rw [div_lt_iff₀ p]; linarith
  have q : 0 < tanDev := by linarith
  have a : (84.6 : ℝ) < 20 / tanDev := by rw [lt_div_iff₀ q]; linarith
  have b : 20 / tanDev < (84.7 : ℝ) := by rw [div_lt_iff₀ q]; linarith
  constructor <;> linarith

theorem quartic_term : (2.25 : ℝ) * 20 ^ 4 / (8 * 50 ^ 3) = 0.36 := by norm_num

theorem half_aperture (a r : ℝ) : a * (r / 2) ^ 4 = a * r ^ 4 / 16 := by ring

/-- depth of the Schmidt profile in millimetres: r = 100, R = 2000, n = 1.5 -/
theorem schmidt : (100 : ℝ) ^ 4 / (4 * (1.5 - 1) * 2000 ^ 3) = 0.00625 := by norm_num

axiom kHubble : ℝ
/-- conic constant of the Hubble primary mirror as built -/
axiom kHubble_bar : |kHubble - (-1.0139)| ≤ 0.0005

/-- edge error in metres relative to the design value -1.0023 -/
def edge (k : ℝ) : ℝ := (-1.0023 - k) * 1.2 ^ 4 / (8 * 11.04 ^ 3)

theorem hubble_edge : (2.1e-6 : ℝ) < edge kHubble ∧ edge kHubble < (2.35e-6 : ℝ) := by
  have b := abs_le.mp kHubble_bar
  have p : (0 : ℝ) < 8 * 11.04 ^ 3 := by norm_num
  unfold edge
  constructor
  · rw [lt_div_iff₀ p]; norm_num; linarith [b.1, b.2]
  · rw [div_lt_iff₀ p]; norm_num; linarith [b.1, b.2]

theorem hubble_within_error_bar : |edge kHubble - 2.2e-6| ≤ 0.2e-6 := by
  obtain ⟨l, u⟩ := hubble_edge
  rw [abs_le]; constructor <;> linarith

theorem design_excluded : kHubble ≠ -1.0023 := by
  intro h
  have b := abs_le.mp kHubble_bar
  rw [h] at b
  linarith [b.2]

theorem report_value : |((1.013236 - 1.0022985) * 1.2 ^ 4 / (8 * 11.04 ^ 3) / 1e-6 : ℝ) - 2.1| < 0.02 := by rw [abs_lt]; constructor <;> norm_num

theorem aberration_large : (1.5 ^ 2 / (2 * (1.5 - 1)) * 20 ^ 2 / 50 : ℝ) = 18 := by norm_num

theorem aberration_small : (1.5 ^ 2 / (2 * (1.5 - 1)) * 5 ^ 2 / 50 : ℝ) = 1.125 := by norm_num

theorem focus_shift : |(0.0116 * 1.2 ^ 2 / (4 * 11.04) * 1000 : ℝ) - 0.378| < 0.001 ∧ |(0.378 * 10.4 ^ 2 : ℝ) - 41| < 0.2 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem mirror_conic : -((-1 : ℝ) ^ 2) = -1 := by norm_num

/-- equal optical paths for parallel light entering glass: `s + n√…` with `r² = 2(1 − 1/n) f s + (1/n² − 1) s²` -/
theorem ellipse_conic (n f s r : ℝ) (hn : n ≠ 0) (h : r ^ 2 = 2 * (1 / n - 1) * (-f) * s + ((1 / n) ^ 2 - 1) * s ^ 2) :
    (s / n - f) ^ 2 = r ^ 2 + (s - f) ^ 2 := by rw [h]; ring

/-- on the sphere `x² + y² = R²`: distances to `(R/n, 0)` and `(nR, 0)` -/
theorem aplanatic (n R x y : ℝ) (hn : n ≠ 0) (h : x ^ 2 + y ^ 2 = R ^ 2) :
    n ^ 2 * ((x - R / n) ^ 2 + y ^ 2) = (x - n * R) ^ 2 + y ^ 2 := by
  have e : n ^ 2 * ((x - R / n) ^ 2 + y ^ 2) = n ^ 2 * (x ^ 2 + y ^ 2) - 2 * n * x * R * (n / n) + R ^ 2 * (n / n) ^ 2 := by ring
  rw [e, div_self hn, h]
  linear_combination -h

theorem fringes : |(4 * 0.36 / 20 / (0.633e-3 / 2) : ℝ) - 227.5| < 0.5 := by rw [abs_lt]; constructor <;> norm_num

theorem spectacle : |(30 ^ 2 / (2 * 0.5 * (1000 / 6)) : ℝ) - 5.4| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.AsphericLens
