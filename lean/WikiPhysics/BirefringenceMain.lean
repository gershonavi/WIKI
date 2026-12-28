import WikiPhysics.Basic

/-!
# Birefringence — שבירה כפולה

**Experimental axiom:** Huygens (Treatise on Light, 1690, ch. V): the ray that meets a cleavage face of calcite perpendicularly is refracted by "about
6 degrees 40 minutes". The bar ± 30' is **ours**; it is written for the tangent of the angle: tan 6°10' > 0.1080, tan 7°10' < 0.1258.
* `walkoff_within_error_bar`: tan δ = (n_o² − n_e²)t/(n_e² + n_o²t²) with n_o = 1.6584, n_e = 1.4864 and an axis at 44.6° (t = 0.9861) lies inside.
Huygens' ordinary ratio 5 : 3 against 1.6584 is compared in `ordinary_ratio`.

Theory: `walkoff_formula` (difference of two angles), `index_limits`, `index_between` (n(θ) lies between n_e and n_o), `crossed_polarizers`
(|1 − e^{iΓ}|²/4 = sin²(Γ/2)), `half_wave`. Arithmetic: `quarter_wave_quartz`, `display`, `photoelastic`, `thickness_shift`.

**Not checked:** the refractive indices (standard tables), the energy argument, the medical and geophysical statements.
-/

namespace WikiPhysics.BirefringenceMain

noncomputable section

axiom tanHuygens : ℝ
axiom tanHuygens_bar : 0.1080 ≤ tanHuygens ∧ tanHuygens ≤ 0.1258

def walkoff (o e' t : ℝ) : ℝ := (o ^ 2 - e' ^ 2) * t / (e' ^ 2 + o ^ 2 * t ^ 2)

theorem walkoff_within_error_bar : (0.1080 : ℝ) ≤ walkoff 1.6584 1.4864 0.9861 ∧ walkoff 1.6584 1.4864 0.9861 ≤ (0.1258 : ℝ) := by
  unfold walkoff; constructor <;> norm_num

theorem walkoff_close : |walkoff 1.6584 1.4864 0.9861 - tanHuygens| < 0.018 := by
  obtain ⟨a, b⟩ := tanHuygens_bar
  have h : walkoff 1.6584 1.4864 0.9861 < (0.1094 : ℝ) := by unfold walkoff; norm_num
  have l := walkoff_within_error_bar.1
  rw [abs_lt]; constructor <;> linarith

theorem ordinary_ratio : |(5 / 3 : ℝ) - 1.6584| < 0.009 := by rw [abs_lt]; constructor <;> norm_num

/-- tan(φ − θ) with tan φ = (o²/e²) t -/
theorem walkoff_formula (o e' t : ℝ) (he : e' ≠ 0) :
    (o ^ 2 / e' ^ 2 * t - t) / (1 + o ^ 2 / e' ^ 2 * t * t) = walkoff o e' t := by
  have h2 : e' ^ 2 ≠ 0 := pow_ne_zero 2 he
  have hp : 0 < e' ^ 2 + o ^ 2 * t ^ 2 := by positivity
  have h1 : 1 + o ^ 2 / e' ^ 2 * t * t = (e' ^ 2 + o ^ 2 * t ^ 2) / e' ^ 2 := by field_simp
  have h3 : o ^ 2 / e' ^ 2 * t - t = (o ^ 2 - e' ^ 2) * t / e' ^ 2 := by field_simp
  unfold walkoff
  rw [h1, h3, div_div_div_cancel_right₀ h2]

/-- 1/n² for a wave normal at angle θ to the axis -/
def invsq (o e' θ : ℝ) : ℝ := Real.cos θ ^ 2 / o ^ 2 + Real.sin θ ^ 2 / e' ^ 2

theorem index_limits (o e' : ℝ) : invsq o e' 0 = 1 / o ^ 2 ∧ invsq o e' (Real.pi / 2) = 1 / e' ^ 2 := by
  unfold invsq; constructor <;> simp

theorem index_between (o e' θ : ℝ) (h : 1 / o ^ 2 ≤ 1 / e' ^ 2) : 1 / o ^ 2 ≤ invsq o e' θ ∧ invsq o e' θ ≤ 1 / e' ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have e1 : invsq o e' θ = 1 / o ^ 2 + Real.sin θ ^ 2 * (1 / e' ^ 2 - 1 / o ^ 2) := by
    unfold invsq
    have : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    rw [this]; ring
  have h2 : 0 ≤ Real.sin θ ^ 2 * (1 / e' ^ 2 - 1 / o ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have h3 : Real.sin θ ^ 2 * (1 / e' ^ 2 - 1 / o ^ 2) ≤ 1 * (1 / e' ^ 2 - 1 / o ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Real.cos θ)]) (by linarith)
  rw [e1]; constructor <;> linarith

theorem crossed_polarizers (G : ℝ) : ((1 - Real.cos (2 * G)) ^ 2 + Real.sin (2 * G) ^ 2) / 4 = Real.sin G ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq (2 * G)
  have h2 : Real.cos (2 * G) = 1 - 2 * Real.sin G ^ 2 := by rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq G]
  have h3 : (1 - Real.cos (2 * G)) ^ 2 + Real.sin (2 * G) ^ 2 = 2 - 2 * Real.cos (2 * G) := by linear_combination h1
  rw [h3, h2]; ring

theorem quarter_wave_quartz : |(589 / (4 * 0.0091) : ℝ) - 16181| < 1 ∧ |(0.0091 * 1e6 / 589 : ℝ) - 15.45| < 0.01 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem display : (0.1 : ℝ) * 2.75e-6 = 550e-9 / 2 := by norm_num

theorem photoelastic : (5e-11 : ℝ) * 10e6 * 0.01 = 5e-6 ∧ (9 : ℝ) < 5e-6 / 550e-9 := by constructor <;> norm_num

theorem thickness_shift : |20 * walkoff 1.6584 1.4864 0.9861 - (2.18 : ℝ)| < 0.02 := by
  unfold walkoff; rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.BirefringenceMain
