import WikiPhysics.Basic

/-!
# Bloch equations (משוואות בלוך)

Checks of the derivations and worked numbers of the article.

* **Relaxation**: `M_z(t) = M₀ + (M_z(0) − M₀) e^{−t/T₁}` satisfies `dM_z/dt = −(M_z − M₀)/T₁`
  and `|M_xy| e^{−t/T₂}` satisfies `dM/dt = −M/T₂` (as `HasDerivAt` statements); the inversion
  recovery `1 − 2 e^{−t/T₁}` vanishes at `t = T₁ ln 2`; 693 ms for `T₁ = 1000 ms`.
* **Nutation**: `v = M₀ sin ω₁t`, `M_z = M₀ cos ω₁t` solve `v̇ = ω₁ M_z`, `Ṁ_z = −ω₁ v`.
* **Rotating frame**: the components of `M × (ω₁, 0, Δω)` are `(Δω v, ω₁ M_z − Δω u, −ω₁ v)`.
* **Steady state**: the closed forms `u, v, M_z` with `D = 1 + (Δω T₂)² + ω₁² T₁ T₂` make all
  three right-hand sides vanish (exact algebra); the saturation bound `x/(1 + x²) ≤ 1/2`.
* **Ernst angle**: at `cos θ = E₁` the derivative numerator `cos θ (1 − E₁ cos θ) − E₁ sin² θ`
  vanishes; the steady-state signal `(1−E)·s/(1 − E²)` equals `√((1−E)/(1+E))` when `s² = 1 − E²`.
* **Numbers**: Larmor frequency at 1.5 T (63.86–63.87 MHz), 90° pulse length at 10 μT
  (0.587 ms), linewidth `1/(π · 0.1)` and its power-broadened value, the optimal `B₁`,
  Curie-law polarisation `γħB₀/(2k_BT)` at 1.5 T and 310 K and the proton density of water.

**Experimental axiom**: the proton gyromagnetic ratio `γ_p = 2.6752218744 × 10⁸ s⁻¹ T⁻¹`
(CODATA 2018, from memory). The published standard uncertainty is `0.0000000011 × 10⁸`; we use a
wider bar of **our** own, ±1 s⁻¹ T⁻¹. The theorem `gamma_within_error_bar` proves that
`γ_p = g_p e/(2 m_p)`, computed from the proton g-factor `g_p = 5.5856946893` and the proton mass
`m_p = 1.67262192369 × 10⁻²⁷ kg` (CODATA 2018, from memory, typed as definitions) and the exact
`e`, falls inside the bar. This is a consistency check between measured constants, not a
first-principles prediction (`g_p` is not computed from QCD).
Not checked: the exponential values `e^{−0.5}`, `e^{−3}`, `e^{−0.1}` and the arccos of the
Ernst angle (quoted numerically), and the Bloch–Torrey diffusion term.
-/

namespace WikiPhysics.BlochEquations

open Real

noncomputable section

/-! ## Relaxation -/

def Mz (M0 Mz0 T1 t : ℝ) : ℝ := M0 + (Mz0 - M0) * Real.exp (-t / T1)

theorem Mz_ode (M0 Mz0 T1 t : ℝ) (hT : T1 ≠ 0) :
    HasDerivAt (Mz M0 Mz0 T1) (-(Mz M0 Mz0 T1 t - M0) / T1) t := by
  have h1 : HasDerivAt (fun s => -s / T1) (-1 / T1) t := by
    simpa using ((hasDerivAt_id t).neg).div_const T1
  have h2 := ((h1.exp).const_mul (Mz0 - M0)).const_add M0
  unfold Mz
  convert h2 using 1
  first | (field_simp; ring) | field_simp | ring

def Mxy (A T2 t : ℝ) : ℝ := A * Real.exp (-t / T2)

theorem Mxy_ode (A T2 t : ℝ) (hT : T2 ≠ 0) :
    HasDerivAt (Mxy A T2) (-(Mxy A T2 t) / T2) t := by
  have h1 : HasDerivAt (fun s => -s / T2) (-1 / T2) t := by
    simpa using ((hasDerivAt_id t).neg).div_const T2
  have h2 := (h1.exp).const_mul A
  unfold Mxy
  convert h2 using 1
  first | (field_simp; ring) | field_simp | ring

/-- inversion recovery `M₀(1 − 2e^{−t/T₁})` vanishes at `t = T₁ ln 2` -/
theorem inversion_null (M0 T1 : ℝ) (hT : T1 ≠ 0) :
    M0 * (1 - 2 * Real.exp (-(T1 * Real.log 2) / T1)) = 0 := by
  have : -(T1 * Real.log 2) / T1 = -Real.log 2 := by first | (field_simp; ring) | field_simp
  rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem null_1000ms : 693 < 1000 * Real.log 2 ∧ 1000 * Real.log 2 < 694 := by
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  constructor <;> linarith

/-! ## Nutation during a pulse -/

theorem nutation_v (M0 w1 t : ℝ) :
    HasDerivAt (fun s => M0 * Real.sin (w1 * s)) (w1 * (M0 * Real.cos (w1 * t))) t := by
  have h := ((hasDerivAt_id' t).const_mul w1).sin.const_mul M0
  convert h using 1 <;> first | rfl | ring

theorem nutation_z (M0 w1 t : ℝ) :
    HasDerivAt (fun s => M0 * Real.cos (w1 * s)) (-w1 * (M0 * Real.sin (w1 * t))) t := by
  have h := ((hasDerivAt_id' t).const_mul w1).cos.const_mul M0
  convert h using 1 <;> first | rfl | ring

/-! ## Rotating frame: the cross product -/

def crossX (a2 a3 b2 b3 : ℝ) : ℝ := a2 * b3 - a3 * b2
def crossY (a1 a3 b1 b3 : ℝ) : ℝ := a3 * b1 - a1 * b3
def crossZ (a1 a2 b1 b2 : ℝ) : ℝ := a1 * b2 - a2 * b1

/-- components of `M × (ω₁, 0, Δω)` with `M = (u, v, M_z)` -/
theorem rotating_frame (u v mz dw w1 : ℝ) :
    crossX v mz 0 dw = dw * v ∧ crossY u mz w1 dw = w1 * mz - dw * u ∧ crossZ u v w1 0 = -(w1 * v) := by
  unfold crossX crossY crossZ; refine ⟨by ring, by ring, by ring⟩

/-! ## Steady state under continuous irradiation -/

def Dn (dw w1 T1 T2 : ℝ) : ℝ := 1 + (dw * T2) ^ 2 + w1 ^ 2 * T1 * T2

theorem Dn_pos (dw w1 T1 T2 : ℝ) (h1 : 0 < T1) (h2 : 0 < T2) : 0 < Dn dw w1 T1 T2 := by
  unfold Dn; positivity

theorem steady_u (M0 dw w1 T1 T2 : ℝ) (h1 : 0 < T1) (h2 : 0 < T2) :
    dw * (w1 * T2 / Dn dw w1 T1 T2 * M0) - (dw * w1 * T2 ^ 2 / Dn dw w1 T1 T2 * M0) / T2 = 0 := by
  have hD := (Dn_pos dw w1 T1 T2 h1 h2).ne'
  have hT2 := h2.ne'
  first | (field_simp; ring) | field_simp

theorem steady_v (M0 dw w1 T1 T2 : ℝ) (h1 : 0 < T1) (h2 : 0 < T2) :
    -dw * (dw * w1 * T2 ^ 2 / Dn dw w1 T1 T2 * M0) + w1 * ((1 + (dw * T2) ^ 2) / Dn dw w1 T1 T2 * M0)
      - (w1 * T2 / Dn dw w1 T1 T2 * M0) / T2 = 0 := by
  have hD := (Dn_pos dw w1 T1 T2 h1 h2).ne'
  have hT2 := h2.ne'
  first | (field_simp; ring) | field_simp

theorem steady_z (M0 dw w1 T1 T2 : ℝ) (h1 : 0 < T1) (h2 : 0 < T2) :
    -w1 * (w1 * T2 / Dn dw w1 T1 T2 * M0) - ((1 + (dw * T2) ^ 2) / Dn dw w1 T1 T2 * M0 - M0) / T1 = 0 := by
  have hD := (Dn_pos dw w1 T1 T2 h1 h2).ne'
  have hT1 := h1.ne'
  unfold Dn at *
  first | (field_simp; ring) | field_simp

/-- saturation: `x/(1+x²) ≤ 1/2` -/
theorem saturation_bound (x : ℝ) : x / (1 + x ^ 2) ≤ 1 / 2 := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg (1 - x)]

theorem saturation_max : (1 : ℝ) / (1 + 1 ^ 2) = 1 / 2 := by norm_num

/-! ## Ernst angle -/

theorem ernst_stationary (E θ : ℝ) (h : Real.cos θ = E) :
    Real.cos θ * (1 - E * Real.cos θ) - E * Real.sin θ ^ 2 = 0 := by
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [hs, ← h]; ring

theorem ernst_signal (E s : ℝ) (hE : 0 < 1 + E) (hE1 : E < 1) (hs : 0 ≤ s) (hss : s ^ 2 = 1 - E ^ 2) :
    (1 - E) * s / (1 - E * E) = Real.sqrt ((1 - E) / (1 + E)) := by
  have h1 : 0 < 1 - E := by linarith
  have hE' : 1 + E ≠ 0 := hE.ne'
  have hden : (1 - E * E) = (1 - E) * (1 + E) := by ring
  rw [hden, mul_div_mul_left _ _ h1.ne']
  have key : (1 - E) / (1 + E) = (s / (1 + E)) ^ 2 := by
    rw [div_pow, hss]; first | (field_simp; ring) | field_simp
  rw [key, Real.sqrt_sq (div_nonneg hs hE.le)]

/-! ## Numbers -/

def gammaP : ℝ := 2.6752218744e8

theorem larmor_15T : 63.86e6 < gammaP * 1.5 / (2 * π) ∧ gammaP * 1.5 / (2 * π) < 63.87e6 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < 2 * π := by positivity
  unfold gammaP
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem pulse90 : 0.587e-3 < (π / 2) / (gammaP * 1e-5) ∧ (π / 2) / (gammaP * 1e-5) < 0.588e-3 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < gammaP * 1e-5 := by unfold gammaP; norm_num
  constructor
  · rw [lt_div_iff₀ hp]; unfold gammaP; nlinarith
  · rw [div_lt_iff₀ hp]; unfold gammaP; nlinarith

theorem linewidth : 3.18 < 1 / (π * 0.1) ∧ 1 / (π * 0.1) < 3.19 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < π * 0.1 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem sqrt2_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  constructor
  · rw [show (1.4142 : ℝ) = Real.sqrt (1.4142 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (1.4143 : ℝ) = Real.sqrt (1.4143 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem power_broadened : 4.49 < 3.18 * Real.sqrt 2 ∧ 3.18 * Real.sqrt 2 < 4.51 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds; constructor <;> nlinarith

/-- optimal `ω₁ = 1/√(T₁T₂) = √10` and the corresponding `B₁` -/
theorem optimal_B1 (w : ℝ) (h1 : 3.162 < w) (h2 : w < 3.163) :
    1.18e-8 < w / gammaP ∧ w / gammaP < 1.19e-8 := by
  have hp : 0 < gammaP := by unfold gammaP; norm_num
  constructor
  · rw [lt_div_iff₀ hp]; unfold gammaP; nlinarith
  · rw [div_lt_iff₀ hp]; unfold gammaP; nlinarith

theorem sqrt10_bounds : (3.162 : ℝ) < Real.sqrt 10 ∧ Real.sqrt 10 < 3.163 := by
  constructor
  · rw [show (3.162 : ℝ) = Real.sqrt (3.162 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (3.163 : ℝ) = Real.sqrt (3.163 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

def hbar : ℝ := 1.054571817e-34

/-- Curie-law polarisation of protons at 1.5 T and 310 K: about 4.94 ppm -/
theorem polarisation : 4.94e-6 < gammaP * hbar * 1.5 / (2 * kB * 310) ∧
    gammaP * hbar * 1.5 / (2 * kB * 310) < 4.95e-6 := by
  unfold gammaP hbar kB; constructor <;> norm_num

/-- protons per cubic metre of water -/
theorem proton_density : 6.68e28 < 2 * (1e6 / 18.015) * NA ∧ 2 * (1e6 / 18.015) * NA < 6.69e28 := by
  unfold NA; constructor <;> norm_num

/-! ## Experimental axiom: proton gyromagnetic ratio -/

def gP : ℝ := 5.5856946893
def mP : ℝ := 1.67262192369e-27

def gammaTheory : ℝ := gP * e / (2 * mP)

axiom gamma_exp : ℝ
/-- our bar: ±1 s⁻¹T⁻¹ around the CODATA 2018 value -/
axiom gamma_exp_bar : 267522186.44 ≤ gamma_exp ∧ gamma_exp ≤ 267522188.44

theorem gammaTheory_bounds : 267522187.4 < gammaTheory ∧ gammaTheory < 267522187.5 := by
  unfold gammaTheory gP e mP; constructor <;> norm_num

theorem gamma_within_error_bar : |gammaTheory - 267522187.44| ≤ 1 := by
  obtain ⟨h1, h2⟩ := gammaTheory_bounds
  rw [abs_le]; constructor <;> linarith

theorem gamma_theory_vs_exp : |gammaTheory - gamma_exp| ≤ 1.1 := by
  obtain ⟨h1, h2⟩ := gammaTheory_bounds
  obtain ⟨e1, e2⟩ := gamma_exp_bar
  rw [abs_le]; constructor <;> linarith

end

end WikiPhysics.BlochEquations
