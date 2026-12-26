import WikiPhysics.Basic

/-!
# Opacity (אטימות (אופטיקה))

Checks of the worked examples of the article. No experimental axiom: the examples are
consequences of the attenuation law and of standard formulas with rounded inputs (ours);
tabulated opacities are inputs, not predictions that can be compared here.

* **Attenuation law**: `I = I₀ e^{−τ}` solves `dI/dτ = −I` (checked with `HasDerivAt`);
  the transmitted fraction at `τ = 1` is between 0.367 and 0.368.
* **Thomson opacity** `σ_T/(2 m_u)` (cm²/g) with `σ_T = 6.6524587 × 10⁻²⁵ cm²`,
  `m_u = 1.66053907 × 10⁻²⁴ g`: between 0.2003 and 0.2004; for `X = 0.7`, `0.2003·1.7` is
  between 0.340 and 0.341.
* **Eddington luminosity** `4πGMc/κ` for one solar mass and `κ = 0.4 cm²/g` (cgs):
  between `1.249 × 10³⁸` and `1.251 × 10³⁸ erg/s`.
-/

namespace WikiPhysics.OpacityOptics

open Real

theorem attenuation (I0 τ : ℝ) :
    HasDerivAt (fun τ => I0 * Real.exp (-τ)) (-(I0 * Real.exp (-τ))) τ := by
  have := ((hasDerivAt_id τ).neg.exp).const_mul I0
  convert this using 1
  first | (simp; ring) | simp | ring

theorem transmission_tau_one : 0.367 < Real.exp (-1) ∧ Real.exp (-1) < 0.368 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  rw [Real.exp_neg]
  have hp : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hp]; first | linarith | (norm_num; linarith)
  · rw [inv_lt_comm₀ hp (by norm_num)]; first | linarith | (norm_num; linarith)

theorem thomson_opacity : 0.2003 < (6.6524587e-25 : ℝ) / (2 * 1.66053907e-24) ∧
    (6.6524587e-25 : ℝ) / (2 * 1.66053907e-24) < 0.2004 := by
  constructor <;> norm_num

theorem thomson_solar : 0.340 < (0.2003 : ℝ) * 1.7 ∧ (0.2003 : ℝ) * 1.7 < 0.341 := by
  constructor <;> norm_num

noncomputable def eddington : ℝ := 4 * π * 6.6743e-8 * 1.98847e33 * 2.99792458e10 / 0.4

theorem eddington_bounds : 1.249e38 < eddington ∧ eddington < 1.251e38 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  unfold eddington
  have hk : (4 * π * 6.6743e-8 * 1.98847e33 * 2.99792458e10 / 0.4 : ℝ)
      = π * (4 * 6.6743e-8 * 1.98847e33 * 2.99792458e10 / 0.4) := by ring
  rw [hk]
  have c1 : (3.9787e37 : ℝ) < 4 * 6.6743e-8 * 1.98847e33 * 2.99792458e10 / 0.4 := by norm_num
  have c2 : (4 * 6.6743e-8 * 1.98847e33 * 2.99792458e10 / 0.4 : ℝ) < 3.9789e37 := by norm_num
  generalize (4 * 6.6743e-8 * 1.98847e33 * 2.99792458e10 / 0.4 : ℝ) = k at c1 c2 ⊢
  constructor <;> nlinarith

end WikiPhysics.OpacityOptics
