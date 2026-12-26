import WikiPhysics.Basic

/-!
# Scattering (פיזור (פיזיקה))

* **No experimental axiom specific to this article.** The article is an overview; its numbers
  are worked examples of standard formulas (classical and quantum cross sections, Thomson,
  Rayleigh, Compton), not comparisons with a particular measurement. The only measured input
  is the CODATA electron mass of `WikiPhysics.Basic` (published bar), used for the Compton
  wavelength.
* **Exact calculus and algebra.**
  - `hard_sphere_impact`: `b(θ) = a cos(θ/2)` has derivative `−(a/2) sin(θ/2)`;
    `hard_sphere_cross_section`: `b |db/dθ| / sin θ = a²/4` (isotropic), using `sin θ = 2 sin(θ/2) cos(θ/2)`.
  - `rutherford_cross_section`: with `b = K cot(θ/2)` and `|db/dθ| = K/(2 sin²(θ/2))`,
    `b |db/dθ| / sin θ = K²/(4 sin⁴(θ/2))`.
  - `s_wave_bound`: `4π sin²(ka)/k² ≤ 4π a²` (from `|sin x| ≤ |x|`).
  - `compton_formula_90`: at `θ = 90°`, `(h/mc)(1 − cos θ) = h/mc`.
* **Numbers.** Rutherford: `K = 2·79·1.44/(2·5) = 22.75 fm`, the closest approach `45.5 fm`, and
  `dσ/dΩ(90°) = (K/2)²/sin⁴45° ∈ (517, 518) fm²/sr`; the Compton wavelength
  `h/(m_e c) ∈ (2.42631, 2.42632) pm`; the Thomson cross section `(8π/3) r_e² ∈ (6.652, 6.653) × 10⁻²⁹ m²`
  for `r_e = 2.8179403 fm` (given number); the Rayleigh blue-to-red ratio `(700/450)⁴ ∈ (5.85, 5.86)`;
  the Beer–Lambert survival `e^{-1}` is not evaluated.
* **Not checked.** The Born approximation integral, the partial-wave expansion and the optical
  theorem, the Mie and anomalous-diffraction curves of the figure.
-/

namespace WikiPhysics.ScatteringPhysics
open WikiPhysics

noncomputable section

theorem hard_sphere_impact (a θ : ℝ) :
    HasDerivAt (fun t => a * Real.cos (t / 2)) (-(a / 2) * Real.sin (θ / 2)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have h2 := (h1.cos).const_mul a
  refine h2.congr_deriv ?_
  ring

theorem hard_sphere_cross_section (a s c : ℝ) (hs : s ≠ 0) (hc : c ≠ 0) :
    (a * c) * ((a / 2) * s) / (2 * s * c) = a ^ 2 / 4 := by
  field_simp
  ring

theorem rutherford_cross_section (K s c : ℝ) (hs : s ≠ 0) (hc : c ≠ 0) :
    (K * (c / s)) * (K / (2 * s ^ 2)) / (2 * s * c) = K ^ 2 / (4 * s ^ 4) := by
  field_simp
  ring

theorem s_wave_bound (k a : ℝ) (hk : 0 < k) :
    4 * Real.pi * Real.sin (k * a) ^ 2 / k ^ 2 ≤ 4 * Real.pi * a ^ 2 := by
  have h1 : |Real.sin (k * a)| ≤ |k * a| := Real.abs_sin_le_abs
  have h3 := abs_le.mp h1
  have h2 : Real.sin (k * a) ^ 2 ≤ |k * a| ^ 2 := sq_le_sq' h3.1 h3.2
  rw [sq_abs] at h2
  have hk2 : 0 < k ^ 2 := by positivity
  rw [div_le_iff₀ hk2]
  have hp : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hp]

theorem compton_formula_90 (lc : ℝ) : lc * (1 - Real.cos (Real.pi / 2)) = lc := by
  rw [Real.cos_pi_div_two]; ring

/-! ## Numbers -/

theorem rutherford_K : (2 * 79 * 1.44 : ℝ) / (2 * 5) = 22.752 ∧ (2 * 79 * 1.44 : ℝ) / 5 = 45.504 := by
  constructor <;> norm_num

theorem sin45_fourth : (Real.sqrt 2 / 2) ^ 4 = 1 / 4 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : (Real.sqrt 2 / 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 / 16 := by ring
  rw [this, h]; norm_num

theorem rutherford_90 : 517 < (22.752 / 2 : ℝ) ^ 2 / (1 / 4) ∧ (22.752 / 2 : ℝ) ^ 2 / (1 / 4) < 518 := by
  constructor <;> norm_num

theorem compton_wavelength : 2.42631e-12 < h / (m_e * c) ∧ h / (m_e * c) < 2.42632e-12 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  have hpos : 0 < m_e * c := by unfold c; nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]; unfold h c; nlinarith
  · rw [div_lt_iff₀ hpos]; unfold h c; nlinarith

theorem thomson_cross_section :
    6.652e-29 < 8 * Real.pi / 3 * (2.8179403e-15) ^ 2 ∧ 8 * Real.pi / 3 * (2.8179403e-15) ^ 2 < 6.653e-29 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem rayleigh_ratio : 5.85 < ((700 : ℝ) / 450) ^ 4 ∧ ((700 : ℝ) / 450) ^ 4 < 5.86 := by
  constructor <;> norm_num

end

end WikiPhysics.ScatteringPhysics
