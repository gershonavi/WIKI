import WikiPhysics.Basic

/-!
# Frame-dragging (גרירת מערכות ייחוס)

Exact statements:
* `zero_momentum`: zero angular momentum means `φ'/t' = -g_tφ/g_φφ`; `weak_field`: with the weak-field metric this is
  `2 G J/(c² r³)`;
* `polar_average`: for a polar orbit `3 J/2 - J = J/2`; `supplementary`: the classical part cancels for supplementary
  inclinations;
* worked numbers for the Earth's surface, LAGEOS, Gravity Probe B and a black hole.

Experiment (axiom, published error): `gpb`: 37.2 ± 7.2 mas/yr (Everitt et al. 2011).
* `gpb_within_error_bar`: the drift computed here from G, J, r and the declination of the guide star lies in the bar;
* `newton_outside_error_bar`: zero drift is excluded.
Inputs, rounded: J = 5.86e33 kg m²/s for the Earth and cos 16.8° = 0.957 (from memory).
Not checked: the solution of the field equations that gives the weak-field `g_tφ`; the LARES 2 result (only its relative
uncertainty was available to us).
-/

namespace WikiPhysics.FrameDragging

noncomputable section

open Real

theorem zero_momentum (gtp gpp t' p' : ℝ) (hg : gpp ≠ 0) (ht : t' ≠ 0) (h : gtp * t' + gpp * p' = 0) :
    p' / t' = -gtp / gpp := by
  rw [div_eq_div_iff ht hg]; linarith

theorem weak_field (K r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    -(-(K / r) * s ^ 2) / (r ^ 2 * s ^ 2) = K / r ^ 3 := by
  field_simp

theorem polar_average (J : ℝ) : 3 * (J / 2) - J = J / 2 := by ring

theorem supplementary (k w i : ℝ) : (k * cos i + w) + (k * cos (π - i) + w) = 2 * w := by
  rw [cos_pi_sub]; ring

def GN : ℝ := 6.6743e-11
def JE : ℝ := 5.86e33
/-- milliarcseconds per radian, rounded -/
def mas : ℝ := 2.06264806e8
def yr : ℝ := 3.15576e7

/-- drift `f · G J/(c² r³)` in mas per year -/
def rate (f r : ℝ) : ℝ := f * GN * JE / (c ^ 2 * r ^ 3) * yr * mas

theorem surface : (218 : ℝ) < rate 2 6.371e6 ∧ rate 2 6.371e6 < (220 : ℝ) := by
  unfold rate GN JE c yr mas; norm_num

theorem lageos : (30.6 : ℝ) < rate 2 1.227e7 ∧ rate 2 1.227e7 < (30.8 : ℝ) := by
  unfold rate GN JE c yr mas; norm_num

theorem gyro : (39.0 : ℝ) < rate 0.5 7.027e6 * 0.957 ∧ rate 0.5 7.027e6 * 0.957 < (39.2 : ℝ) := by
  unfold rate GN JE c yr mas; norm_num

axiom gpb : ℝ
axiom gpb_bar : (pm 37.2 7.2).mem gpb

theorem gpb_within_error_bar : (pm 37.2 7.2).mem (rate 0.5 7.027e6 * 0.957) := by
  obtain ⟨a, b⟩ := gyro
  constructor
  · show (37.2 : ℝ) - 7.2 ≤ _
    linarith
  · show _ ≤ (37.2 : ℝ) + 7.2
    linarith

theorem newton_outside_error_bar : 0 < gpb := by
  have h : (37.2 : ℝ) - 7.2 ≤ gpb := gpb_bar.1
  linarith

/-- horizon frequency for spin 0.9: `√(1 - 0.81)` lies between 0.435 and 0.436 -/
theorem horizon : (6350 : ℝ) < 1 / (2 * 4.9255e-5) * (0.9 / (1 + √(1 - 0.9 ^ 2))) ∧
    1 / (2 * 4.9255e-5) * (0.9 / (1 + √(1 - 0.9 ^ 2))) < (6370 : ℝ) := by
  have h1 : (0.4358 : ℝ) < √(1 - 0.9 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √(1 - 0.9 ^ 2) < (0.4360 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : (0 : ℝ) < 1 + √(1 - 0.9 ^ 2) := by linarith
  rw [← mul_div_assoc]
  constructor
  · rw [lt_div_iff₀ hp]
    have : (6350 : ℝ) * (1 + √(1 - 0.9 ^ 2)) < 6350 * 1.4360 := by linarith
    have e : (6350 * 1.4360 : ℝ) < 1 / (2 * 4.9255e-5) * 0.9 := by norm_num
    linarith
  · rw [div_lt_iff₀ hp]
    have : (6370 : ℝ) * 1.4358 < 6370 * (1 + √(1 - 0.9 ^ 2)) := by linarith
    have e : 1 / (2 * 4.9255e-5) * 0.9 < (6370 * 1.4358 : ℝ) := by norm_num
    linarith

end

end WikiPhysics.FrameDragging
