import WikiPhysics.Basic

/-!
# Kerr metric (מטריקת קר)

Units `G = c = 1`. Checks of the worked examples of the article.

* `r± = M ± √(M² − a²)` are the roots of `Δ = r² − 2Mr + a²`; `r₊ + r₋ = 2M`, `r₊ r₋ = a²`.
* On the outer horizon `r₊² + a² = 2 M r₊`, so the area `4π(r₊² + a²) = 8π M r₊`.
* The ergosurface `r_E = M + √(M² − a² cos² θ)` is a root of `g_tt ∝ r² − 2Mr + a² cos² θ`.
* Extremal hole (`a = M`): `r₊ = M`, irreducible mass `M/√2`, so the extractable fraction
  `1 − 1/√2` is between 0.292 and 0.293.
* ISCO (Bardeen–Press–Teukolsky): with `a = 0`: `Z₁ = Z₂ = 3`, `r = 6M`; with `a = M`:
  `Z₁ = 1`, `Z₂ = 2`, prograde `r = M`, retrograde `r = 9M`. Radiative efficiencies
  `1 − √(8/9)` (between 0.0571 and 0.0573) and `1 − 1/√3` (between 0.422 and 0.423).

**Experimental axiom**: the diameter of the emission ring of M87* measured by the Event Horizon
Telescope (2019), `42 ± 3 μas` (published value and bar, quoted from memory). The prediction
`2√27 · GM/(c² D)` for the shadow (Schwarzschild value; for Kerr it changes by a few percent
only) with `M = 6.5 × 10⁹ M☉` and `D = 16.8 Mpc` is about 39.7 μas, inside the bar
(`shadow_within_error_bar`). **Caveat**: the EHT mass `6.5 × 10⁹ M☉` was itself inferred from the
ring size, so this is a consistency check, not an independent prediction. `GM☉/c² = 1476.6 m`
and `1 Mpc = 3.0857 × 10²² m` are our rounded inputs.
-/

namespace WikiPhysics.KerrMetric

open Real

noncomputable def Delta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

theorem horizon_roots (M a : ℝ) (h : a ^ 2 ≤ M ^ 2) :
    Delta M a (M + Real.sqrt (M ^ 2 - a ^ 2)) = 0 ∧ Delta M a (M - Real.sqrt (M ^ 2 - a ^ 2)) = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ M ^ 2 - a ^ 2 by linarith)
  unfold Delta; constructor <;> nlinarith [hs]

theorem horizon_sum_product (M a : ℝ) (h : a ^ 2 ≤ M ^ 2) :
    (M + Real.sqrt (M ^ 2 - a ^ 2)) + (M - Real.sqrt (M ^ 2 - a ^ 2)) = 2 * M ∧
    (M + Real.sqrt (M ^ 2 - a ^ 2)) * (M - Real.sqrt (M ^ 2 - a ^ 2)) = a ^ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ M ^ 2 - a ^ 2 by linarith)
  constructor
  · ring
  · nlinarith [hs]

theorem area_identity (M a r : ℝ) (h : Delta M a r = 0) : r ^ 2 + a ^ 2 = 2 * M * r := by
  unfold Delta at h; linarith

theorem ergosurface_root (M a c : ℝ) (h : a ^ 2 * c ^ 2 ≤ M ^ 2) :
    (M + Real.sqrt (M ^ 2 - a ^ 2 * c ^ 2)) ^ 2 - 2 * M * (M + Real.sqrt (M ^ 2 - a ^ 2 * c ^ 2))
      + a ^ 2 * c ^ 2 = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ M ^ 2 - a ^ 2 * c ^ 2 by linarith)
  nlinarith [hs]

/-- Extremal: `r₊ = M`. -/
theorem extremal_horizon (M : ℝ) : M + Real.sqrt (M ^ 2 - M ^ 2) = M := by simp

/-- Extractable fraction `1 − 1/√2`. -/
theorem extraction_fraction : 0.292 < 1 - 1 / Real.sqrt 2 ∧ 1 - 1 / Real.sqrt 2 < 0.293 := by
  have h1 : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [show (1.4142 : ℝ) = Real.sqrt (1.4142 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 1.4143 := by
    rw [show (1.4143 : ℝ) = Real.sqrt (1.4143 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp : 0 < Real.sqrt 2 := by linarith
  have u1 : 1 / Real.sqrt 2 < 0.708 := by rw [div_lt_iff₀ hp]; nlinarith
  have u2 : 0.707 < 1 / Real.sqrt 2 := by rw [lt_div_iff₀ hp]; nlinarith
  constructor <;> linarith

/-- ISCO radius in units of M, given `Z₁, Z₂` and the root `s = √((3 − Z₁)(3 + Z₁ + 2Z₂))`. -/
def isco (Z2 s : ℝ) (sign : ℝ) : ℝ := 3 + Z2 - sign * s

theorem isco_schwarzschild : Real.sqrt (3 * 0 ^ 2 + 3 ^ 2) = 3 ∧ (3 - 3) * (3 + 3 + 2 * 3) = (0 : ℝ) ∧
    isco 3 0 1 = 6 := by
  refine ⟨?_, by norm_num, by unfold isco; norm_num⟩
  rw [show (3 * 0 ^ 2 + 3 ^ 2 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem isco_extremal : Real.sqrt (3 * 1 ^ 2 + 1 ^ 2) = 2 ∧
    Real.sqrt ((3 - 1) * (3 + 1 + 2 * 2)) = 4 ∧ isco 2 4 1 = 1 ∧ isco 2 4 (-1) = 9 := by
  refine ⟨?_, ?_, by unfold isco; norm_num, by unfold isco; norm_num⟩
  · rw [show (3 * 1 ^ 2 + 1 ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [show ((3 - 1) * (3 + 1 + 2 * 2) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Efficiency at `a = 0`: `1 − √(8/9)`. -/
theorem efficiency_schwarzschild : 0.0571 < 1 - Real.sqrt (8 / 9) ∧ 1 - Real.sqrt (8 / 9) < 0.0573 := by
  have h1 : (0.9427 : ℝ) < Real.sqrt (8 / 9) := by
    rw [show (0.9427 : ℝ) = Real.sqrt (0.9427 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt (8 / 9) < 0.9429 := by
    rw [show (0.9429 : ℝ) = Real.sqrt (0.9429 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Efficiency at `a = M` (prograde): `1 − 1/√3`. -/
theorem efficiency_extremal : 0.422 < 1 - 1 / Real.sqrt 3 ∧ 1 - 1 / Real.sqrt 3 < 0.423 := by
  have h1 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [show (1.732 : ℝ) = Real.sqrt (1.732 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 3 < 1.7321 := by
    rw [show (1.7321 : ℝ) = Real.sqrt (1.7321 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp : 0 < Real.sqrt 3 := by linarith
  have u1 : 1 / Real.sqrt 3 < 0.578 := by rw [div_lt_iff₀ hp]; nlinarith
  have u2 : 0.577 < 1 / Real.sqrt 3 := by rw [lt_div_iff₀ hp]; nlinarith
  constructor <;> linarith

/-! ## M87* shadow -/

/-- Angular gravitational radius `GM/(c² D)` in microarcseconds. -/
noncomputable def thetaG : ℝ := 6.5e9 * 1476.6 / (16.8 * 3.0857e22) * (180 * 3600 * 1e6) / π

/-- Shadow diameter `2√27 θ_g`, with `√27` bounded by `5.196 < √27 < 5.1962`. -/
noncomputable def shadow : ℝ := 2 * Real.sqrt 27 * thetaG

axiom ringM87 : ℝ
/-- EHT 2019: `42 ± 3 μas`. -/
axiom ringM87_bar : (WikiPhysics.pm 42 3).mem ringM87

theorem thetaG_bounds : 3.81 < thetaG ∧ thetaG < 3.83 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have hp : 0 < π := pi_pos
  unfold thetaG
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem shadow_within_error_bar : (WikiPhysics.pm 42 3).mem shadow := by
  have h1 : (5.196 : ℝ) < Real.sqrt 27 := by
    rw [show (5.196 : ℝ) = Real.sqrt (5.196 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 27 < 5.1962 := by
    rw [show (5.1962 : ℝ) = Real.sqrt (5.1962 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨t1, t2⟩ := thetaG_bounds
  unfold shadow WikiPhysics.pm WikiPhysics.Bar.mem
  constructor <;> nlinarith

end WikiPhysics.KerrMetric
