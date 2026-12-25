import WikiPhysics.Basic

/-!
# Acoustoelectronic interaction (אינטראקציה אקוסטו-אלקטרונית)

No experimental axiom. The CdS-like parameters (coupling `K² = 0.036`, shear sound velocity
1750 m/s, mobility 0.03 m²/(V s)) are illustrative input numbers.

Exact checks:
* White's attenuation `α = (K²/2)(ω_c/v_s) γ / (γ² + (ω_c/ω + ω/ω_D)²)`, `γ = 1 − v_d/v_s`:
  for positive parameters, `α < 0` (amplification) exactly when `v_d > v_s`, and `α = 0` at `v_d = v_s`;
* the frequency term obeys `(ω_c/ω + ω/ω_D)² ≥ 4 ω_c/ω_D`, with equality at `ω² = ω_c ω_D`;
* the peak in conductivity: `x/(γ² + (x + b)²) ≤ 1/(2(√(γ² + b²) + b))`, i.e. the AM–GM step;
  we prove the algebraic core `(x − s)² ≥ 0 ⇒ x² + s² ≥ 2 x s`;
* Weinreich relation: the force balance `n e E = α_I I / v_s` gives `E = α_I I/(n e v_s)`;
* drift threshold `v_s/μ = 1750/0.03` between 58 333 and 58 334 V/m;
* surface-acoustic-wave pump: `I = e f` at 2.7 GHz is between 0.4325 and 0.4326 nA.
-/

namespace WikiPhysics.AcoustoelectronicInteraction

open WikiPhysics Real

noncomputable def white (K2 ωc vs ω ωD γ : ℝ) : ℝ :=
  K2 / 2 * (ωc / vs) * γ / (γ ^ 2 + (ωc / ω + ω / ωD) ^ 2)

theorem white_denominator_pos (ωc ω ωD γ : ℝ) (hc : 0 < ωc) (hw : 0 < ω) (hD : 0 < ωD) :
    0 < γ ^ 2 + (ωc / ω + ω / ωD) ^ 2 := by
  have : 0 < ωc / ω + ω / ωD := by positivity
  positivity

theorem white_gain_iff (K2 ωc vs ω ωD vd : ℝ) (hK : 0 < K2) (hc : 0 < ωc) (hs : 0 < vs)
    (hw : 0 < ω) (hD : 0 < ωD) :
    white K2 ωc vs ω ωD (1 - vd / vs) < 0 ↔ vs < vd := by
  have hden := white_denominator_pos ωc ω ωD (1 - vd / vs) hc hw hD
  have hpre : 0 < K2 / 2 * (ωc / vs) := by positivity
  unfold white
  rw [div_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · linarith
    · have : 1 - vd / vs < 0 := by
        by_contra hc'
        push_neg at hc'
        nlinarith [mul_nonneg hpre.le hc']
      rw [sub_neg, one_lt_div hs] at this
      exact this
  · intro h
    right
    refine ⟨?_, hden⟩
    have : 1 - vd / vs < 0 := by
      rw [sub_neg, one_lt_div hs]; exact h
    exact mul_neg_of_pos_of_neg hpre this

theorem white_zero_at_sound_velocity (K2 ωc vs ω ωD : ℝ) :
    white K2 ωc vs ω ωD 0 = 0 := by
  unfold white; simp

theorem frequency_term_bound (ωc ω ωD : ℝ) (hw : 0 < ω) (hD : 0 < ωD) :
    4 * (ωc / ωD) ≤ (ωc / ω + ω / ωD) ^ 2 := by
  have hw' : ω ≠ 0 := hw.ne'
  have hD' : ωD ≠ 0 := hD.ne'
  have h : (ωc / ω + ω / ωD) ^ 2 - 4 * (ωc / ωD) = (ωc / ω - ω / ωD) ^ 2 := by
    field_simp <;> ring
  nlinarith [sq_nonneg (ωc / ω - ω / ωD)]

theorem frequency_term_optimum (ωc ω ωD : ℝ) (hw : 0 < ω) (hD : 0 < ωD)
    (hopt : ω ^ 2 = ωc * ωD) : (ωc / ω + ω / ωD) ^ 2 = 4 * (ωc / ωD) := by
  have hw' : ω ≠ 0 := hw.ne'
  have hD' : ωD ≠ 0 := hD.ne'
  have h1 : ωc / ω = ω / ωD := by
    rw [div_eq_div_iff hw' hD']; linear_combination -hopt
  rw [h1]
  have : (ω / ωD + ω / ωD) ^ 2 = 4 * (ω ^ 2 / ωD ^ 2) := by ring
  rw [this, hopt]; field_simp <;> ring

theorem amgm_core (x s : ℝ) : 2 * x * s ≤ x ^ 2 + s ^ 2 := by nlinarith [sq_nonneg (x - s)]

theorem weinreich (n e' E αI I vs : ℝ) (hn : n ≠ 0) (he : e' ≠ 0) (hs : vs ≠ 0)
    (h : n * e' * E = αI * I / vs) : E = αI * I / (n * e' * vs) := by
  have hne : n * e' ≠ 0 := mul_ne_zero hn he
  calc E = n * e' * E / (n * e') := by field_simp
    _ = αI * I / vs / (n * e') := by rw [h]
    _ = αI * I / (n * e' * vs) := by rw [div_div]; ring

theorem drift_threshold : 58333 < (1750 : ℝ) / 0.03 ∧ (1750 : ℝ) / 0.03 < 58334 := by
  constructor <;> norm_num

theorem saw_pump_current : 0.4325e-9 < e * 2.7e9 ∧ e * 2.7e9 < 0.4326e-9 := by
  unfold e; constructor <;> norm_num

end WikiPhysics.AcoustoelectronicInteraction
