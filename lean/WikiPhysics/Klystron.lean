import WikiPhysics.Basic

/-!
# Klystron (קליסטרון)

Checks of the derivations and worked numbers in the article.

Exact algebra and analysis (no data):
* `gap_integral`: the energy a gap of transit angle `2w` gives an electron is proportional to
  `∫_{-w}^{w} sin(φ + u) du = 2 sin φ sin w`; this is the origin of the coupling coefficient
  `M = sin(θg/2)/(θg/2)`.
* `phase_deriv`: `d/dφ₁ (φ₁ + θ₀ − X sin φ₁) = 1 − X cos φ₁`, the Jacobian in the
  charge-conservation formula `i₂ = I₀ / |1 − X cos ωt₁|`.
* `eta_le`: with `M ≤ 1`, `J₁ ≤ 0.582` and `V₂ ≤ V₀` the efficiency `M J₁ V₂ / V₀` is at most
  0.582 (the ballistic limit).
* `sc_le_ballistic`: the space-charge current modulation `A (ω/ω_q) sin(ω_q z / v₀)` never exceeds
  the linear ballistic one `A ω z / v₀` (because `sin x ≤ x`).
* `reflex_phase`: return phase minus departure phase is `2π(n + 3/4)`;
  `repeller_time`: `2v / (e E / m) = 2 m v D / (e (V₀+V_R))` for `E = (V₀+V_R)/D`;
  `reflex_omega_form`: the mode condition written with `ω = 2πf` reduces to the form with `f`.

Worked numbers (constants: exact `e` from `Basic`, `mₑ` rounded to `9.109e-31` kg,
`ε₀` rounded to `8.854e-12` F/m; these are definitions, not measurements):
* `v0sq_10kV`: `2eV₀/mₑ ∈ (3.517, 3.519)×10¹⁵` m²/s² at 10 kV.
* `sin_0318`: `0.981·0.318 < sin 0.318 < 0.985·0.318`, so `M ∈ (0.981, 0.985)` for a 2 mm gap
  (from Mathlib's bound `|sin x − (x − x³/6)| ≤ |x|⁴·5/96`).
* `theta0_example`, `L_example`: `θ₀ = 2·1.841/0.0983 ∈ (37.45, 37.46)` and
  `L = θ₀ v₀/ω ∈ (0.117, 0.119)` m (with `v₀ = 5.931e7` m/s, `f = 3` GHz).
* `J1poly_max`: the power series of `J₁` truncated after the `x⁹` term gives
  `J₁(1.841) ∈ (0.5818, 0.5820)`. The neglected tail is not bounded here.
* `pout_example`, `gain_example`: `½·0.983·1.164·10⁴ ∈ (5700, 5750)` W and
  `½·0.967·37.45·10⁻⁴·10⁴ ∈ (18.0, 18.2)` (the shunt resistance 10 kΩ is an illustrative input).
* `wp_sq_example`, `zq_example`: `ω_p² ∈ (2.65, 2.68)×10¹⁹` s⁻² for `n₀ = 8.37×10¹⁵` m⁻³, and
  `π v₀ / (2 ω_q) ∈ (0.0600, 0.0602)` m for `ω_q = 1.55×10⁹` (the reduction factor 0.3 is illustrative).
* `beta_sq_350kV`, `nonrel_fails`: at 350 kV, `β² ∈ (0.647, 0.649)` while the non-relativistic
  formula gives `β² = 700/511 > 1`.
* `sqrt_s_bounds`, `S0_value` … `S3_invalid`: reflex-klystron mode voltages
  `V₀+V_R = 2Df √(2mₑV₀/e)/(n+3/4)` for `V₀ = 300` V, `D = 1` mm, `f = 9.4` GHz:
  n = 0: (1463, 1465) V; n = 1: (627, 628) V; n = 2: (399, 400) V; n = 3: below 300 V, so the
  reflector would have to be positive and the mode does not exist.

Experiment (one axiom):
* `eta5045`: the efficiency of the SLAC 5045 klystron. The bar `[0.40, 0.50]` is **ours**, built
  around the approximate figures 65 MW, 350 kV, 414 A quoted from memory in the article.
  `eta5045_estimate_within_error_bar`: `65/(0.350·414)` lies in the bar;
  `eta5045_below_ballistic_limit`: the measured efficiency is below the ballistic limit 0.5818
  (the lower end of `J1poly_max`), as the theory requires.
-/

namespace WikiPhysics.Klystron

noncomputable section

/-! ## Exact relations -/

theorem gap_integral (φ w : ℝ) :
    ∫ u in (-w)..w, Real.sin (φ + u) = 2 * Real.sin φ * Real.sin w := by
  rw [intervalIntegral.integral_comp_add_left Real.sin φ, integral_sin]
  rw [show φ + -w = φ - w by ring, Real.cos_sub, Real.cos_add]
  ring

theorem phase_deriv (θ0 X φ : ℝ) :
    HasDerivAt (fun p => p + θ0 - X * Real.sin p) (1 - X * Real.cos φ) φ := by
  have h1 : HasDerivAt (fun p : ℝ => p + θ0) 1 φ := (hasDerivAt_id' φ).add_const θ0
  have h2 : HasDerivAt (fun p => X * Real.sin p) (X * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul X
  exact h1.sub h2

theorem eta_le (M J V2 V0 : ℝ) (hM : 0 ≤ M) (hM1 : M ≤ 1) (hJ : 0 ≤ J) (hJ1 : J ≤ 0.582)
    (hV : 0 ≤ V2) (hV2 : V2 ≤ V0) (hV0 : 0 < V0) : M * J * V2 / V0 ≤ 0.582 := by
  rw [div_le_iff₀ hV0]
  have hMJ : M * J ≤ 0.582 := by nlinarith
  have hMJ0 : 0 ≤ M * J := mul_nonneg hM hJ
  nlinarith

theorem sc_le_ballistic (A ω ωq z v0 : ℝ) (hA : 0 ≤ A) (hω : 0 < ω) (hq : 0 < ωq)
    (hz : 0 ≤ z) (hv : 0 < v0) :
    A * (ω / ωq) * Real.sin (ωq * z / v0) ≤ A * (ω * z / v0) := by
  have hx : 0 ≤ ωq * z / v0 := by positivity
  have hs := Real.sin_le hx
  have hc : 0 ≤ A * (ω / ωq) := by positivity
  calc A * (ω / ωq) * Real.sin (ωq * z / v0) ≤ A * (ω / ωq) * (ωq * z / v0) :=
        mul_le_mul_of_nonneg_left hs hc
    _ = A * (ω * z / v0) := by first | (field_simp; ring) | field_simp

theorem reflex_phase (n : ℝ) :
    (2 * Real.pi * (n + 1) + Real.pi / 2) - Real.pi = 2 * Real.pi * (n + 3 / 4) := by ring

theorem repeller_time (m v D q V0 VR : ℝ) (hm : m ≠ 0) (hD : D ≠ 0) (hq : q ≠ 0)
    (hV : V0 + VR ≠ 0) :
    2 * v / (q * ((V0 + VR) / D) / m) = 2 * m * v * D / (q * (V0 + VR)) := by
  first | (field_simp; ring) | field_simp

theorem reflex_omega_form (D f r n : ℝ) (hn : n + 3 / 4 ≠ 0) :
    2 * D * (2 * Real.pi * f) * r / (2 * Real.pi * (n + 3 / 4)) = 2 * D * f * r / (n + 3 / 4) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

/-! ## Worked numbers -/

/-- Electron mass rounded to four digits, kg. -/
def me : ℝ := 9.109e-31
/-- Vacuum permittivity rounded, F/m. -/
def eps0 : ℝ := 8.854e-12

def v0sq (V0 : ℝ) : ℝ := 2 * WikiPhysics.e * V0 / me

theorem v0sq_10kV : 3.517e15 < v0sq 1e4 ∧ v0sq 1e4 < 3.519e15 := by
  constructor <;> norm_num [v0sq, me, WikiPhysics.e]

theorem sin_0318 : (0.981 : ℝ) * 0.318 < Real.sin 0.318 ∧ Real.sin 0.318 < (0.985 : ℝ) * 0.318 := by
  have hx : |(0.318 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := Real.sin_bound hx
  rw [abs_of_pos (show (0 : ℝ) < 0.318 by norm_num)] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num at h1 h2 ⊢
  constructor <;> linarith

theorem theta0_example : (37.45 : ℝ) < 2 * 1.841 / 0.0983 ∧ 2 * 1.841 / 0.0983 < (37.46 : ℝ) := by
  constructor <;> norm_num

theorem L_example :
    (0.117 : ℝ) < 37.457 * 5.931e7 / (2 * Real.pi * 3e9) ∧
      37.457 * 5.931e7 / (2 * Real.pi * 3e9) < (0.119 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < 2 * Real.pi * 3e9 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

def J1poly (x : ℝ) : ℝ := x / 2 - x ^ 3 / 16 + x ^ 5 / 384 - x ^ 7 / 18432 + x ^ 9 / 1474560

theorem J1poly_max : (0.5818 : ℝ) < J1poly 1.841 ∧ J1poly 1.841 < (0.5820 : ℝ) := by
  constructor <;> norm_num [J1poly]

theorem pout_example : (5700 : ℝ) < 0.5 * 0.983 * 1.164 * 1e4 ∧ 0.5 * 0.983 * 1.164 * 1e4 < (5750 : ℝ) := by
  constructor <;> norm_num

theorem gain_example :
    (18.0 : ℝ) < 0.5 * 0.967 * 37.45 * 1e-4 * 1e4 ∧ 0.5 * 0.967 * 37.45 * 1e-4 * 1e4 < (18.2 : ℝ) := by
  constructor <;> norm_num

def wp_sq (n0 : ℝ) : ℝ := n0 * WikiPhysics.e ^ 2 / (eps0 * me)

theorem wp_sq_example : 2.65e19 < wp_sq 8.37e15 ∧ wp_sq 8.37e15 < 2.68e19 := by
  constructor <;> norm_num [wp_sq, eps0, me, WikiPhysics.e]

theorem zq_example :
    (0.0600 : ℝ) < Real.pi * 5.931e7 / (2 * 1.55e9) ∧ Real.pi * 5.931e7 / (2 * 1.55e9) < (0.0602 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

def gam350 : ℝ := 1 + 350 / 511

theorem beta_sq_350kV : (0.647 : ℝ) < 1 - 1 / gam350 ^ 2 ∧ 1 - 1 / gam350 ^ 2 < (0.649 : ℝ) := by
  constructor <;> norm_num [gam350]

theorem nonrel_fails : (1 : ℝ) < 2 * 350 / 511 := by norm_num

/-! ## Reflex klystron modes -/

/-- `2 mₑ V₀ / e` for `V₀ = 300` V. -/
def s : ℝ := 2 * me * 300 / WikiPhysics.e
def Dgap : ℝ := 1e-3
def fX : ℝ := 9.4e9
/-- `V₀ + V_R` for mode `n`. -/
def S (n : ℝ) : ℝ := 2 * Dgap * fX * Real.sqrt s / (n + 3 / 4)

theorem sqrt_s_bounds : 5.840e-5 < Real.sqrt s ∧ Real.sqrt s < 5.841e-5 := by
  constructor
  · have h : Real.sqrt ((5.840e-5 : ℝ) ^ 2) < Real.sqrt s :=
      Real.sqrt_lt_sqrt (by positivity) (by norm_num [s, me, WikiPhysics.e])
    rwa [Real.sqrt_sq (by norm_num)] at h
  · have h : Real.sqrt s < Real.sqrt ((5.841e-5 : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num [s, me, WikiPhysics.e]) (by norm_num [s, me, WikiPhysics.e])
    rwa [Real.sqrt_sq (by norm_num)] at h

theorem S0_value : (1463 : ℝ) < S 0 ∧ S 0 < 1465 := by
  obtain ⟨h1, h2⟩ := sqrt_s_bounds
  unfold S Dgap fX
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem S1_value : (627 : ℝ) < S 1 ∧ S 1 < 628 := by
  obtain ⟨h1, h2⟩ := sqrt_s_bounds
  unfold S Dgap fX
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem S2_value : (399 : ℝ) < S 2 ∧ S 2 < 400 := by
  obtain ⟨h1, h2⟩ := sqrt_s_bounds
  unfold S Dgap fX
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Mode n = 3 would need `V₀ + V_R < V₀ = 300` V, i.e. a positive reflector. -/
theorem S3_invalid : S 3 < 300 := by
  obtain ⟨_, h2⟩ := sqrt_s_bounds
  unfold S Dgap fX
  rw [div_lt_iff₀ (by norm_num)]; linarith

/-! ## Experiment -/

/-- Efficiency of the SLAC 5045 klystron (unknown real number). -/
axiom eta5045 : ℝ
/-- Our bar, around the approximate figures 65 MW / (350 kV · 414 A) quoted from memory. -/
axiom eta5045_bar : (0.40 : ℝ) ≤ eta5045 ∧ eta5045 ≤ 0.50

theorem eta5045_estimate_within_error_bar :
    (0.40 : ℝ) ≤ 65 / (0.350 * 414) ∧ 65 / (0.350 * 414) ≤ (0.50 : ℝ) := by
  constructor <;> norm_num

theorem eta5045_below_ballistic_limit : eta5045 < J1poly 1.841 := by
  have h := eta5045_bar.2
  have h2 := J1poly_max.1
  linarith

end

end WikiPhysics.Klystron
