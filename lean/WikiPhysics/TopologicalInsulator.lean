import WikiPhysics.Basic

/-!
# Topological insulator — מבודד טופולוגי

* **Fu–Kane parity product for the lattice model of the article.** The spin-up block is
  `h(k) = sin kₓ σₓ + sin k_y σ_y + (m + cos kₓ + cos k_y) σ_z`, inversion is `σ_z`, and at the
  four time-reversal-invariant momenta `d_z = m+2, m, m, m−2`. The occupied band at such a point
  has parity `−sign d_z`. `parityProd m` is the product of the four parities, and
  `(−1)^ν = parityProd m`. Proved: `parityProd m = −1` (topological, ν = 1) for `−2 < m < 0` and
  for `0 < m < 2`, and `= +1` (trivial) for `m < −2` and `m > 2`; the article's examples
  `m = −1` and `m = −3` are special cases.
* **Dirac spectrum:** `E = √(m² + a²)` solves `(E − m)(E + m) − a² = 0`, the characteristic
  equation of `[[m, a], [a*, −m]]` with `|a| = ħ v k`.
* **Jackiw–Rebbi edge state:** `y ↦ exp(−κ y)` has derivative `−κ exp(−κ y)`; this is the
  first-order equation that the zero mode satisfies on the side of the domain wall where
  the mass is positive.
* **Numbers:** `h/e² ∈ (25812.807, 25812.808) Ω`, `h/(2e²) ∈ (12906.403, 12906.404) Ω`,
  `2e²/h ∈ (7.7480, 7.7481) × 10⁻⁵ S` (exact SI constants); the Dirac-cone density example
  `k_F = √(4π n)` for `n = 10¹⁶ m⁻²` lies in `(3.544, 3.545) × 10⁸ m⁻¹`; the decay length
  `ħv/m = 3.29 eV·Å / 0.15 eV ∈ (21.9, 22.0) Å`.
* **Measured value (axiom; the bar is ours).** The zero-field Hall resistance of the quantum
  anomalous Hall state in Cr-doped (Bi,Sb)₂Te₃ (Chang et al., 2013) was reported to reach
  `h/e²`, about 25.8 kΩ. We encode it as `ρ_yx ∈ 25.8 ± 0.2 kΩ` (our conservative bar, not the
  paper's), and `qah_within_error_bar` proves that the theoretical value `h/e²` (Chern number
  1) lies inside it.
* **Not checked:** the Chern numbers (computed numerically for the figure), Kramers' theorem
  and the no-backscattering argument (proved in the text), and the material parameters
  (the Bi₂Se₃ gap ≈ 0.3 eV and surface velocity ≈ 5 × 10⁵ m/s, approximate values).
-/

namespace WikiPhysics.TopologicalInsulator
open WikiPhysics Real

noncomputable section

/-- Product of the parities `−sign d_z` at the four TRIM points. -/
def parityProd (m : ℝ) : ℝ :=
  (-(Real.sign (m + 2))) * (-(Real.sign m)) * (-(Real.sign m)) * (-(Real.sign (m - 2)))

theorem nontrivial_neg (m : ℝ) (h1 : -2 < m) (h2 : m < 0) : parityProd m = -1 := by
  unfold parityProd
  rw [Real.sign_of_pos (by linarith : (0:ℝ) < m + 2), Real.sign_of_neg h2,
    Real.sign_of_neg (by linarith : m - 2 < 0)]
  norm_num

theorem nontrivial_pos (m : ℝ) (h1 : 0 < m) (h2 : m < 2) : parityProd m = -1 := by
  unfold parityProd
  rw [Real.sign_of_pos (by linarith : (0:ℝ) < m + 2), Real.sign_of_pos h1,
    Real.sign_of_neg (by linarith : m - 2 < 0)]
  norm_num

theorem trivial_low (m : ℝ) (h : m < -2) : parityProd m = 1 := by
  unfold parityProd
  rw [Real.sign_of_neg (by linarith : m + 2 < 0), Real.sign_of_neg (by linarith : m < 0),
    Real.sign_of_neg (by linarith : m - 2 < 0)]
  norm_num

theorem trivial_high (m : ℝ) (h : 2 < m) : parityProd m = 1 := by
  unfold parityProd
  rw [Real.sign_of_pos (by linarith : (0:ℝ) < m + 2), Real.sign_of_pos (by linarith : (0:ℝ) < m),
    Real.sign_of_pos (by linarith : (0:ℝ) < m - 2)]
  norm_num

theorem example_m_minus_one : parityProd (-1) = -1 := nontrivial_neg (-1) (by norm_num) (by norm_num)
theorem example_m_minus_three : parityProd (-3) = 1 := trivial_low (-3) (by norm_num)

theorem dirac_spectrum (m a : ℝ) :
    (sqrt (m ^ 2 + a ^ 2) - m) * (sqrt (m ^ 2 + a ^ 2) + m) - a ^ 2 = 0 := by
  have : sqrt (m ^ 2 + a ^ 2) ^ 2 = m ^ 2 + a ^ 2 := sq_sqrt (by positivity)
  linear_combination this

theorem jackiw_rebbi (κ y : ℝ) :
    HasDerivAt (fun y => exp (-κ * y)) (-κ * exp (-κ * y)) y := by
  have h := ((hasDerivAt_id y).const_mul (-κ)).exp
  convert h using 1
  simp [mul_comm]

theorem von_klitzing : (25812.807 : ℝ) < h / e ^ 2 ∧ h / e ^ 2 < 25812.808 := by
  unfold h e; constructor <;> norm_num

theorem two_channel_resistance : (12906.403 : ℝ) < h / (2 * e ^ 2) ∧ h / (2 * e ^ 2) < 12906.404 := by
  unfold h e; constructor <;> norm_num

theorem two_channel_conductance : (7.7480e-5 : ℝ) < 2 * e ^ 2 / h ∧ 2 * e ^ 2 / h < 7.7481e-5 := by
  unfold h e; constructor <;> norm_num

theorem fermi_wavevector :
    (3.544e8 : ℝ) < sqrt (4 * π * 1e16) ∧ sqrt (4 * π * 1e16) < 3.545e8 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [show (3.544e8 : ℝ) = sqrt ((3.544e8 : ℝ) ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  · rw [show (3.545e8 : ℝ) = sqrt ((3.545e8 : ℝ) ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

theorem decay_length : (21.9 : ℝ) < 3.29 / 0.15 ∧ (3.29 : ℝ) / 0.15 < 22.0 := by
  constructor <;> norm_num

/-- Zero-field Hall resistance of the quantum anomalous Hall state, Ω (measured). -/
axiom rho_yx : ℝ
/-- Chang et al. (2013): about 25.8 kΩ; the bar ±0.2 kΩ is ours. -/
axiom rho_yx_bar : (pm 25800 200).mem rho_yx

theorem qah_within_error_bar : (pm 25800 200).mem (h / e ^ 2) := by
  obtain ⟨a, b⟩ := von_klitzing
  constructor <;> simp only [pm] <;> linarith

end

end WikiPhysics.TopologicalInsulator
