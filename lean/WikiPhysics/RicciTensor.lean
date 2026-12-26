import WikiPhysics.Basic

/-!
# Ricci tensor (טנזור ריצ'י)

* **Measured value (axiom).** The Newtonian constant of gravitation, CODATA 2018/2022:
  `G = 6.67430(15) × 10⁻¹¹ m³ kg⁻¹ s⁻²` (published bar). It enters only the worked example of the
  Newtonian limit. There is no comparison of a prediction with a measurement in this file: the
  article's checks are exact computations on model geometries.
* **Exact calculus (the round 2-sphere).** With `Γ^θ_φφ = −sin θ cos θ` and `Γ^φ_θφ = cot θ`:
  - `d_gamma_theta`: `d/dθ (−sin θ cos θ) = sin² θ − cos² θ`;
  - `d_cot`: `d/dθ (cos θ / sin θ) = −1/sin² θ` (where `sin θ ≠ 0`);
  - `ricci_theta_theta`: `R_θθ = −d(cot θ)/dθ − cot² θ = 1/sin² θ − cos² θ/sin² θ = 1`;
  - `ricci_phi_phi`: `R_φφ = (sin² θ − cos² θ) + cot θ (−sin θ cos θ) − 2(−sin θ cos θ) cot θ = sin² θ`.
  So `Ric = g/a²` on the sphere of radius `a`, and the scalar curvature is `2/a²`.
* **Exact algebra.** `constant_curvature_trace`: contracting `K(g_ac g_bd − g_ad g_bc)` in an
  orthonormal frame of dimension `n` gives `(n − 1)K`; `scalar_sphere`: `n(n−1)/a²` equals `2/a²` for `n = 2`.
  `ricci_flow_sphere`: `a²(t) = a₀² − 2(n−1)t` has derivative `−2(n−1)`, the Ricci-flow equation for a
  round sphere; it vanishes at `t = a₀²/(2(n−1))` (`extinction_time`).
* **Numbers.** The Newtonian limit `R₀₀ ≈ 4πGρ/c²`: for water (1000 kg/m³) in `(9.33, 9.34) × 10⁻²⁴ m⁻²`;
  the disc-area deficit `x²/12` on the Earth for `r = 1000 km`: `(1000/6371)²/12 ∈ (0.00205, 0.00206)`.
* **Not checked.** The general coordinate formula for `R_μν`, the volume expansion of normal
  coordinates, the comparison theorems and the Einstein equations themselves.
-/

namespace WikiPhysics.RicciTensor
open WikiPhysics

noncomputable section

axiom G : ℝ
axiom G_bar : (pm 6.67430e-11 0.00015e-11).mem G

theorem d_gamma_theta (θ : ℝ) :
    HasDerivAt (fun t => -(Real.sin t * Real.cos t)) (Real.sin θ ^ 2 - Real.cos θ ^ 2) θ := by
  have h := ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).neg
  refine h.congr_deriv ?_
  ring

theorem d_cot (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    HasDerivAt (fun t => Real.cos t / Real.sin t) (-1 / Real.sin θ ^ 2) θ := by
  have h := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hs
  refine h.congr_deriv ?_
  have h2 := Real.sin_sq_add_cos_sq θ
  rw [div_eq_div_iff (pow_ne_zero 2 hs) (pow_ne_zero 2 hs)]
  linear_combination (-(Real.sin θ ^ 2)) * h2

theorem ricci_theta_theta (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    -(-1 / Real.sin θ ^ 2) - (Real.cos θ / Real.sin θ) ^ 2 = 1 := by
  have h2 := Real.sin_sq_add_cos_sq θ
  have hs2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rw [div_pow, neg_div, neg_neg, ← sub_div, div_eq_one_iff_eq hs2]
  linarith

theorem ricci_phi_phi (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    (Real.sin θ ^ 2 - Real.cos θ ^ 2) + (Real.cos θ / Real.sin θ) * (-(Real.sin θ * Real.cos θ))
      - 2 * (-(Real.sin θ * Real.cos θ)) * (Real.cos θ / Real.sin θ) = Real.sin θ ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem constant_curvature_trace (n K : ℝ) : K * (n * 1 - 1) = (n - 1) * K := by ring

theorem scalar_sphere (a : ℝ) (ha : a ≠ 0) : (2 : ℝ) * (2 - 1) / a ^ 2 = 2 / a ^ 2 := by ring

theorem ricci_flow_sphere (a0 n t : ℝ) :
    HasDerivAt (fun s => a0 ^ 2 - 2 * (n - 1) * s) (-(2 * (n - 1))) t := by
  have h := ((hasDerivAt_id t).const_mul (2 * (n - 1))).const_sub (a0 ^ 2)
  refine h.congr_deriv ?_
  ring

theorem extinction_time (a0 n : ℝ) (hn : n - 1 ≠ 0) :
    a0 ^ 2 - 2 * (n - 1) * (a0 ^ 2 / (2 * (n - 1))) = 0 := by
  first | (field_simp; ring) | field_simp

/-! ## Numbers -/

theorem newtonian_limit_water :
    9.33e-24 < 4 * Real.pi * G * 1000 / c ^ 2 ∧ 4 * Real.pi * G * 1000 / c ^ 2 < 9.34e-24 := by
  obtain ⟨g1, g2⟩ := G_bar
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hG : 0 < G := by linarith
  have hc : (0 : ℝ) < c ^ 2 := by unfold c; norm_num
  have l1 : 3.141592 * G < Real.pi * G := mul_lt_mul_of_pos_right p1 hG
  have l2 : Real.pi * G < 3.141593 * G := mul_lt_mul_of_pos_right p2 hG
  constructor
  · rw [lt_div_iff₀ hc]; unfold c; nlinarith
  · rw [div_lt_iff₀ hc]; unfold c; nlinarith

theorem disc_deficit : 0.00205 < ((1000 : ℝ) / 6371) ^ 2 / 12 ∧ ((1000 : ℝ) / 6371) ^ 2 / 12 < 0.00206 := by
  constructor <;> norm_num

end

end WikiPhysics.RicciTensor
