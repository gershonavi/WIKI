import WikiPhysics.Basic

/-!
# Rutherford scattering (פיזור רתרפורד)

Checks of the derivation and worked examples of the article.

* **Impulse integral**: `∫_{-φ₀}^{φ₀} cos φ dφ = 2 sin φ₀`, and `sin((π - θ)/2) = cos(θ/2)`.
* **Deflection law**: from `2mv sin(θ/2) = 2kqQ cos(θ/2)/(vb)` follows
  `sin(θ/2)/cos(θ/2) = kqQ/(m v² b)`; the table entries `tan(θ/2) = d/(2b)` and the exact
  case `b = d/2 ⇒ θ = π/2`.
* **Cross section**: `d/dθ[(d/2) cot(θ/2)] = -(d/4)/sin²(θ/2)` (a `HasDerivAt` proof) and
  `(b/sin θ)|db/dθ| = d²/(16 sin⁴(θ/2))` with `sin θ = 2 sin(θ/2) cos(θ/2)`.
* **Gold example**: `d = 2kqQ/(mv²) ∈ (27.4, 27.6) fm` with the article's inputs (`k`, `m`, `q`, `Q`,
  `v` are rounded inputs), kinetic energy in `(8.28, 8.30) MeV`; `45.504 fm` at 5 MeV; head-on
  energy `2·79·1.44/9 ∈ (25, 25.5) MeV`; fraction scattered beyond 90° in a 1 µm foil in
  `(3.4, 3.6)·10⁻⁵`.
* **Lab frame**: `tan θ_lab = 27/4` for aluminium at `θ_cm = 90°`; RBS factor at 180° for Au, Si.
* **Nuclear radius**: `R³ = 1.2³·197` gives `6.98 < R < 6.99 fm`; the uniform-sphere rms radius
  `√(3/5) R` lies in `(5.40, 5.42) fm`.

**Experimental axiom**: rms charge radius of ¹⁹⁷Au from electron scattering / muonic atoms,
`5.4371 ± 0.0038 fm` (published-style value and bar, quoted from memory).
`sphere_model_outside_error_bar`: the crude `1.2 A^{1/3}` uniform-sphere estimate is
**outside** this bar, but within 1 %. And the closest approach `27.5 fm` of the Geiger–Marsden
example exceeds `R + R_α` (so pure Coulomb scattering is expected), checked with `R_α < 1.95 fm`.
-/

namespace WikiPhysics.RutherfordScattering

open WikiPhysics

noncomputable section

/-! ## Impulse integral -/

theorem impulse_integral (φ₀ : ℝ) : ∫ φ in (-φ₀)..φ₀, Real.cos φ = 2 * Real.sin φ₀ := by
  rw [integral_cos, Real.sin_neg]; ring

theorem half_angle (θ : ℝ) : Real.sin ((Real.pi - θ) / 2) = Real.cos (θ / 2) := by
  rw [show (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 by ring, Real.sin_pi_div_two_sub]

theorem deflection_law (m v b K s c : ℝ) (hm : 0 < m) (hv : 0 < v) (hb : 0 < b) (hc : c ≠ 0)
    (h : 2 * m * v * s = 2 * K * c / (v * b)) : s / c = K / (m * v ^ 2 * b) := by
  have h1 : v * b ≠ 0 := by positivity
  have h' : 2 * m * v * s * (v * b) = 2 * K * c := by rw [h, div_mul_cancel₀ _ h1]
  rw [div_eq_div_iff hc (by positivity)]
  linear_combination h' / 2

theorem table : (1 : ℝ) / (2 * 10) = 0.05 ∧ (1 : ℝ) / (2 * 0.5) = 1 ∧ (1 : ℝ) / (2 * 0.125) = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem ninety_degrees : Real.tan (Real.pi / 2 / 2) = 1 := by
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]

/-! ## Cross section -/

theorem db_dtheta (d θ : ℝ) (hs : Real.sin (θ / 2) ≠ 0) :
    HasDerivAt (fun t => d / 2 * (Real.cos (t / 2) / Real.sin (t / 2)))
      (-(d / 4) / Real.sin (θ / 2) ^ 2) θ := by
  have h2 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  have hc : HasDerivAt (fun t => Real.cos (t / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ :=
    (Real.hasDerivAt_cos (θ / 2)).comp θ h2
  have hsn : HasDerivAt (fun t => Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
    (Real.hasDerivAt_sin (θ / 2)).comp θ h2
  have hq := (hc.div hsn hs).const_mul (d / 2)
  convert hq using 1
  have hss := Real.sin_sq_add_cos_sq (θ / 2)
  rw [show -Real.sin (θ / 2) * (1 / 2) * Real.sin (θ / 2) - Real.cos (θ / 2) * (Real.cos (θ / 2) * (1 / 2))
      = -(1 / 2) by linear_combination (-1 / 2 : ℝ) * hss]
  ring

theorem cross_section (d s c : ℝ) (hs : s ≠ 0) (hc : c ≠ 0) :
    d / 2 * (c / s) / (2 * s * c) * (d / (4 * s ^ 2)) = d ^ 2 / (16 * s ^ 4) := by
  first | (field_simp; ring) | field_simp

/-! ## Gold example -/

def kC : ℝ := 8.9875517923e9
def dGold : ℝ := 2 * kC * 3.2e-19 * 1.27e-17 / (6.64e-27 * (2e7) ^ 2)

theorem dGold_bounds : 27.4e-15 < dGold ∧ dGold < 27.6e-15 := by
  unfold dGold kC; constructor <;> norm_num

theorem energy_MeV : 8.28 < (1 / 2 * 6.64e-27 * (2e7 : ℝ) ^ 2) / 1.602176634e-13 ∧
    (1 / 2 * 6.64e-27 * (2e7 : ℝ) ^ 2) / 1.602176634e-13 < 8.30 := by
  constructor <;> norm_num

theorem d_5MeV : 2 * 79 * (1.44 : ℝ) / 5 = 45.504 := by norm_num

theorem headon_touch : 25 < 2 * 79 * (1.44 : ℝ) / 9 ∧ 2 * 79 * (1.44 : ℝ) / 9 < 25.5 := by
  constructor <;> norm_num

/-- Fraction scattered beyond 90°: `n t π (d/2)²` with `n = 19300/(196.97·1.66·10⁻²⁷)`,
`t = 1 µm`, `d = 27.5 fm`. -/
def fraction90 : ℝ := 19300 / (196.97 * 1.66e-27) * 1e-6 * (Real.pi * (13.75e-15) ^ 2)

theorem fraction90_bounds : 3.4e-5 < fraction90 ∧ fraction90 < 3.6e-5 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold fraction90
  constructor <;> norm_num <;> nlinarith

theorem rmin_90 (d : ℝ) : d / 2 * (1 + 1 / Real.sin (Real.pi / 2 / 2)) = d / 2 * (1 + Real.sqrt 2) := by
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
  rw [one_div_div, Real.div_sqrt]

/-! ## Lab frame and RBS -/

theorem lab_Al : Real.sin (Real.pi / 2) / (Real.cos (Real.pi / 2) + 4 / 27) = 6.75 := by
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num

theorem rbs_180_Au : 0.921 < ((196.97 - 4.0026) / (196.97 + 4.0026) : ℝ) ^ 2 ∧
    ((196.97 - 4.0026) / (196.97 + 4.0026) : ℝ) ^ 2 < 0.923 := by
  constructor <;> norm_num

theorem rbs_180_Si : 0.562 < ((28.0855 - 4.0026) / (28.0855 + 4.0026) : ℝ) ^ 2 ∧
    ((28.0855 - 4.0026) / (28.0855 + 4.0026) : ℝ) ^ 2 < 0.564 := by
  constructor <;> norm_num

/-! ## Nuclear radius -/

theorem radius_bounds (R : ℝ) (hR : 0 < R) (h3 : R ^ 3 = 1.2 ^ 3 * 197) : 6.98 < R ∧ R < 6.99 := by
  constructor
  · by_contra hc
    push_neg at hc
    have : R ^ 3 ≤ (6.98 : ℝ) ^ 3 := pow_le_pow_left₀ hR.le hc 3
    rw [h3] at this; norm_num at this
  · by_contra hc
    push_neg at hc
    have : (6.99 : ℝ) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (by norm_num) hc 3
    rw [h3] at this; norm_num at this

theorem rms_sphere (R : ℝ) (hR : 0 < R) (h3 : R ^ 3 = 1.2 ^ 3 * 197) :
    5.40 < Real.sqrt (3 / 5 * R ^ 2) ∧ Real.sqrt (3 / 5 * R ^ 2) < 5.42 := by
  obtain ⟨a, b⟩ := radius_bounds R hR h3
  constructor
  · apply (Real.lt_sqrt (by norm_num)).mpr; nlinarith
  · apply (Real.sqrt_lt' (by norm_num)).mpr; nlinarith

/-- rms charge radius of ¹⁹⁷Au (fm). -/
axiom rAu : ℝ
/-- `5.4371 ± 0.0038 fm` (quoted from memory). -/
axiom rAu_bar : 5.4333 ≤ rAu ∧ rAu ≤ 5.4409

theorem sphere_model_outside_error_bar (R : ℝ) (hR : 0 < R) (h3 : R ^ 3 = 1.2 ^ 3 * 197) :
    Real.sqrt (3 / 5 * R ^ 2) < rAu ∧ rAu < 1.01 * Real.sqrt (3 / 5 * R ^ 2) := by
  obtain ⟨a, b⟩ := rms_sphere R hR h3
  obtain ⟨c, d⟩ := rAu_bar
  constructor <;> linarith

/-- The Geiger–Marsden closest approach (27.4 fm or more) exceeds `R + R_α` (< 6.99 + 1.95). -/
theorem coulomb_only (R : ℝ) (hR : 0 < R) (h3 : R ^ 3 = 1.2 ^ 3 * 197) :
    R + 1.95 < dGold * 1e15 := by
  obtain ⟨a, b⟩ := radius_bounds R hR h3
  obtain ⟨c, _⟩ := dGold_bounds
  nlinarith

/-- `R_α = 1.2 · 4^{1/3} < 1.95`: `1.95³ > 1.2³ · 4`. -/
theorem alpha_radius : (1.2 : ℝ) ^ 3 * 4 < 1.95 ^ 3 := by norm_num

end

end WikiPhysics.RutherfordScattering
