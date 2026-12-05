import WikiPhysics.Basic

/-!
# תורת שדות קונפורמית — algebraic facts

* Inversion `x ↦ x/|x|²` in the plane: `|I(x) − I(y)|² = |x − y|² / (|x|²|y|²)`.
* Two-point function `r^{−2Δ}` scales covariantly: `(λr)^{−2Δ} = λ^{−2Δ} r^{−2Δ}`.
* Cross-ratios are invariant under a common rescaling of all distances.
* Unitary minimal models: `c = 1 − 6/(m(m+1))`; Ising `c = 1/2`, tricritical Ising `7/10`,
  3-state Potts `4/5`; always `c < 1`.
* Kac formula for `m = 3`: `h_{1,2} = 1/16` (spin), `h_{2,1} = 1/2` (energy).
* String theory: bosonic matter `c = 26` cancels ghosts `−26`; superstring matter
  `10·1 + 10·½ = 15` cancels superghosts `−15`.
-/

namespace WikiPhysics.CFT
open WikiPhysics

/-- Inversion in the plane maps distances as `|x−y|²/(|x|²|y|²)`. -/
theorem inversion_distance (x1 x2 y1 y2 : ℝ) (hx : x1 ^ 2 + x2 ^ 2 ≠ 0) (hy : y1 ^ 2 + y2 ^ 2 ≠ 0) :
    (x1 / (x1 ^ 2 + x2 ^ 2) - y1 / (y1 ^ 2 + y2 ^ 2)) ^ 2 +
      (x2 / (x1 ^ 2 + x2 ^ 2) - y2 / (y1 ^ 2 + y2 ^ 2)) ^ 2 =
      ((x1 - y1) ^ 2 + (x2 - y2) ^ 2) / ((x1 ^ 2 + x2 ^ 2) * (y1 ^ 2 + y2 ^ 2)) := by
  field_simp <;> ring

/-- Scale covariance of the two-point function. -/
theorem two_point_scaling (l r Δ : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    (l * r) ^ (-2 * Δ) = l ^ (-2 * Δ) * r ^ (-2 * Δ) :=
  Real.mul_rpow hl hr

/-- Cross-ratio `u = x12² x34² / (x13² x24²)` is unchanged when every squared distance is
multiplied by `λ²`. -/
theorem cross_ratio_scale (a b c d l : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) (hl : l ≠ 0) :
    (l ^ 2 * a) * (l ^ 2 * b) / ((l ^ 2 * c) * (l ^ 2 * d)) = a * b / (c * d) := by
  field_simp <;> ring

/-- Central charge of the unitary minimal model `M(m+1, m)`. -/
noncomputable def cMin (m : ℝ) : ℝ := 1 - 6 / (m * (m + 1))

theorem c_ising : cMin 3 = 1 / 2 := by unfold cMin; norm_num
theorem c_tricritical : cMin 4 = 7 / 10 := by unfold cMin; norm_num
theorem c_potts : cMin 5 = 4 / 5 := by unfold cMin; norm_num

theorem c_lt_one (m : ℝ) (hm : 0 < m) : cMin m < 1 := by
  unfold cMin
  have hp : 0 < m * (m + 1) := by nlinarith
  have : 0 < 6 / (m * (m + 1)) := div_pos (by norm_num) hp
  linarith

/-- Kac formula `h_{r,s} = ((m+1)r − ms)² − 1) / (4m(m+1))`. -/
noncomputable def kac (m r s : ℝ) : ℝ := (((m + 1) * r - m * s) ^ 2 - 1) / (4 * m * (m + 1))

theorem ising_spin : kac 3 1 2 = 1 / 16 := by unfold kac; norm_num
theorem ising_energy : kac 3 2 1 = 1 / 2 := by unfold kac; norm_num
theorem ising_identity : kac 3 1 1 = 0 := by unfold kac; norm_num

/-- Critical dimensions from the central-charge budget. -/
theorem bosonic_string : (26 : ℚ) * 1 + (-26) = 0 := by norm_num
theorem superstring : (10 : ℚ) * 1 + 10 * (1 / 2) = 15 := by norm_num

/-- Unitarity bound for scalars `Δ ≥ (d−2)/2`: in `d = 4` the free scalar has `Δ = 1`, and the
3D Ising spin field (`Δ_σ = 0.5181489(10)`) lies above the 3D bound `1/2`. -/
theorem unitarity_d4 : ((4 : ℝ) - 2) / 2 = 1 := by norm_num
theorem ising3d_above_bound (Δσ : ℝ) (h : (pm 0.5181489 0.0000010).mem Δσ) :
    ((3 : ℝ) - 2) / 2 < Δσ := by
  obtain ⟨h1, h2⟩ := h
  simp only [pm] at h1 h2
  norm_num at h1 ⊢
  linarith

end WikiPhysics.CFT
