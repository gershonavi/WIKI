import WikiPhysics.Basic

/-!
# Tests of general relativity (מבחנים של תורת היחסות הכללית)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `resonant_solution`: `(C/2) φ sin φ` solves `u'' + u = C cos φ` (first and second derivatives);
* `deflection_ratio`: the PPN deflection with `γ = 0` is half of the one with `γ = 1`;
* `brans_dicke`: `1 - (1+ω)/(2+ω) = 1/(2+ω)`.

Numbers: Mercury (radians per orbit, 42.98″ per century), light deflection 1.75″, Shapiro prefactor 19.7 μs,
speed of gravitational waves.

Experiment (three axioms, bars published, values quoted from memory):
* `mercury`: excess perihelion advance `43.11 ± 0.45` arcseconds per century (Clemence 1947);
  `mercury_within_error_bar`: the formula gives a value in `(42.9, 43.1)`, inside; `newton_mercury_outside`: 0 is excluded.
* `sobral`: deflection at the Sun's edge `1.98 ± 0.12` arcseconds (1919, the bar is a probable error).
  `newton_deflection_outside`: the Newtonian 0.875 is excluded. The value 1.75 of general relativity is **not** inside
  this bar either (it is 0.23 below the centre, almost two probable errors): `einstein_not_inside_sobral` records this
  honestly.
* `gammaCassini`: `γ - 1 = (2.1 ± 2.3)·10⁻⁵` (Bertotti et al. 2003), used at two standard deviations:
  `gr_within_error_bar`: `γ = 1` is inside; `brans_dicke_bound`: a Brans–Dicke theory inside the bar has `ω > 39 000`.

Not checked here: the orbit equation itself, the integral for the Newtonian deflection, the binary-pulsar decay rate
and the other experiments listed.
-/

namespace WikiPhysics.TestsOfGeneralRelativity

noncomputable section

theorem resonant_solution (C φ : ℝ) :
    HasDerivAt (fun x => C / 2 * (x * Real.sin x)) (C / 2 * (Real.sin φ + φ * Real.cos φ)) φ ∧
    HasDerivAt (fun x => C / 2 * (Real.sin x + x * Real.cos x))
      (C * Real.cos φ - C / 2 * (φ * Real.sin φ)) φ := by
  constructor
  · have h := ((hasDerivAt_id φ).mul (Real.hasDerivAt_sin φ)).const_mul (C / 2)
    refine h.congr_deriv ?_
    simp only [id]
    ring
  · have h := ((Real.hasDerivAt_sin φ).add
      ((hasDerivAt_id φ).mul (Real.hasDerivAt_cos φ))).const_mul (C / 2)
    refine h.congr_deriv ?_
    simp only [id]
    ring

theorem deflection_ratio (D : ℝ) : (1 + 0) / 2 * D = 1 / 2 * ((1 + 1) / 2 * D) := by ring

theorem brans_dicke (w : ℝ) (h : 2 + w ≠ 0) : 1 - (1 + w) / (2 + w) = 1 / (2 + w) := by
  field_simp
  ring

/-! ## Mercury -/

def GMs : ℝ := 1.3271244e20
def c0 : ℝ := 299792458

/-- Perihelion advance per orbit, radians. -/
def perOrbit : ℝ := 6 * Real.pi * GMs / (c0 ^ 2 * (5.7909e10 * (1 - 0.20563 ^ 2)))

theorem per_orbit_value : 5.018e-7 < perOrbit ∧ perOrbit < 5.019e-7 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold perOrbit GMs c0
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

/-- Arcseconds per Julian century (36525 days, period 87.9691 days). -/
def perCentury : ℝ := perOrbit * (648000 / Real.pi) * (36525 / 87.9691)

theorem per_century_value : 42.9 < perCentury ∧ perCentury < 43.1 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨h1, h2⟩ := per_orbit_value
  have e : perCentury = perOrbit * (648000 * (36525 / 87.9691)) / Real.pi := by
    unfold perCentury; ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; norm_num at h1 ⊢; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; norm_num at h2 ⊢; linarith

axiom mercury : ℝ
axiom mercury_bar : (pm 43.11 0.45).mem mercury

theorem mercury_within_error_bar : (pm 43.11 0.45).mem perCentury := by
  obtain ⟨h1, h2⟩ := per_century_value
  constructor
  · show (43.11 - 0.45 : ℝ) ≤ perCentury; linarith
  · show perCentury ≤ (43.11 + 0.45 : ℝ); linarith

theorem newton_mercury_outside : 0 < mercury := by
  have h : (43.11 - 0.45 : ℝ) ≤ mercury := mercury_bar.1
  linarith

/-! ## Light -/

/-- Deflection at the edge of the Sun, arcseconds. -/
def deflection (γ : ℝ) : ℝ := (1 + γ) / 2 * (4 * GMs / (6.957e8 * c0 ^ 2)) * (648000 / Real.pi)

theorem deflection_gr : 1.75 < deflection 1 ∧ deflection 1 < 1.752 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : deflection 1 = 4 * GMs / (6.957e8 * c0 ^ 2) * 648000 / Real.pi := by
    unfold deflection; ring
  rw [e]
  unfold GMs c0
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; norm_num; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; norm_num; linarith

theorem deflection_newton : deflection 0 < 0.877 := by
  have h := deflection_gr.2
  have e : deflection 0 = 1 / 2 * deflection 1 := by unfold deflection; ring
  rw [e]; linarith

axiom sobral : ℝ
axiom sobral_bar : (pm 1.98 0.12).mem sobral

theorem newton_deflection_outside : deflection 0 < sobral := by
  have h : (1.98 - 0.12 : ℝ) ≤ sobral := sobral_bar.1
  have h2 := deflection_newton
  linarith

theorem einstein_not_inside_sobral : deflection 1 < 1.98 - 0.12 ∧ 1.98 - 2 * 0.12 < deflection 1 := by
  obtain ⟨h1, h2⟩ := deflection_gr
  constructor <;> linarith

theorem shapiro_prefactor : 19.7e-6 < 4 * GMs / c0 ^ 3 ∧ 4 * GMs / c0 ^ 3 < 19.71e-6 := by
  unfold GMs c0; constructor <;> norm_num

/-! ## Cassini -/

axiom gammaCassini : ℝ
/-- Two standard deviations around `1 + 2.1·10⁻⁵`. -/
axiom gammaCassini_bar : (pm (1 + 2.1e-5) (2 * 2.3e-5)).mem gammaCassini

theorem gr_within_error_bar : (pm (1 + 2.1e-5) (2 * 2.3e-5)).mem 1 := by
  constructor
  · show (1 + 2.1e-5 - 2 * 2.3e-5 : ℝ) ≤ 1; norm_num
  · show (1 : ℝ) ≤ 1 + 2.1e-5 + 2 * 2.3e-5; norm_num

theorem brans_dicke_bound (w : ℝ) (hw : 0 < 2 + w) (h : gammaCassini = (1 + w) / (2 + w)) : 39000 < w := by
  have h1 : (1 + 2.1e-5 - 2 * 2.3e-5 : ℝ) ≤ gammaCassini := gammaCassini_bar.1
  have h2 := brans_dicke w hw.ne'
  have h3 : 1 / (2 + w) ≤ 2.5e-5 := by rw [← h2, ← h]; norm_num at h1 ⊢; linarith
  rw [div_le_iff₀ hw] at h3
  norm_num at h3
  linarith

/-! ## GW170817 -/

theorem gw_speed : (1.7 / (1.3e8 * 3.156e7) : ℝ) < 4.2e-16 := by norm_num

end

end WikiPhysics.TestsOfGeneralRelativity
