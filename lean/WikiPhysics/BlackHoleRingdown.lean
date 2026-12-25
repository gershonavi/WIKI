import WikiPhysics.Basic

/-!
# Black hole ringdown spectroscopy (ספקטרוסקופיית צלצול של חורים שחורים)

Experimental input: the LIGO measurement of GW250114 (LVK 2025,
arXiv:2509.08054).  The values are posterior credible intervals as reported:
* remnant source-frame mass `M_f = 62.7 (+1.0/−1.1) M☉`, spin `χ_f = 0.68 ± 0.01`;
* component masses `m1 = 33.6 (+1.2/−0.8)`, `m2 = 32.2 (+0.8/−1.3) M☉`;
* fundamental (2,2,0) mode, detector frame: `f = 247 ± 6 Hz`,
  damping rate `γ = 221 (+39/−32) Hz`.

Theory: `f = (Mω_R)/(2π) · c³/(G M_det)`, `γ = 1/τ = π f / Q`, with
`M_det = (1+z) M_f`.  Honest notes on what is *not* derived here:
* the dimensionless Kerr numbers `Mω_R = 0.5267`, `Q = 3.205` at `χ = 0.68`
  are taken from the Berti–Cardoso–Will fit of the numerically solved
  Teukolsky equation (theory input, not proved in Lean);
* `1 + z = 71.5/65.8` is the ratio of the reported detector-frame and
  source-frame total masses (central values);
* the `within` theorems use the central remnant mass 62.7; over the whole
  mass bar the prediction ranges over about 245.9–254.3 Hz, which only
  overlaps the measured 241–253 Hz.

Exact, assumption-free checks: the photon-sphere maximum of `f(r)/r²` at
`r = 3M` (eikonal limit), and Hawking's area theorem for GW250114 for *every*
value inside the reported mass and spin bars (and any initial spins).
-/

namespace WikiPhysics.BlackHoleRingdown

open WikiPhysics

/-- IAU nominal solar mass parameter `GM☉` (exact by definition), m³ s⁻². -/
def GMsun : ℝ := 1.3271244e20
/-- `GM☉/c³` in seconds (≈ 4.92549 μs). -/
noncomputable def Tsun : ℝ := GMsun / c ^ 3

/-- Detector-frame / source-frame mass ratio `1 + z` (central values). -/
noncomputable def onePlusZ : ℝ := 71.5 / 65.8

/-- Kerr (2,2,0) at χ = 0.68: `Mω_R` and quality factor (fit input). -/
def w220 : ℝ := 0.5267
def Q220 : ℝ := 3.205
/-- Schwarzschild (2,2,0), exact (Leaver): `Mω_R`. -/
def w220_schw : ℝ := 0.37367

/-- Predicted frequency (Hz) for source-frame mass `M` (in M☉) and `Mω_R = w`. -/
noncomputable def fPred (w M : ℝ) : ℝ := w / (2 * Real.pi * (M * onePlusZ * Tsun))
/-- Predicted damping rate `γ = π f / Q = w / (2 M_det Q)` (Hz). -/
noncomputable def gammaPred (w Q M : ℝ) : ℝ := w / (2 * (M * onePlusZ * Tsun) * Q)

/-! ## Experimental values (GW250114) -/
def Mf_bar : Bar := ⟨61.6, 63.7⟩
def chi_bar : Bar := ⟨0.67, 0.69⟩
def m1_bar : Bar := ⟨32.8, 34.8⟩
def m2_bar : Bar := ⟨30.9, 33.0⟩
def f220_bar : Bar := ⟨241, 253⟩
def gamma220_bar : Bar := ⟨189, 260⟩
axiom Mf_obs : ℝ
axiom Mf_obs_bar : Mf_bar.mem Mf_obs
axiom f220_obs : ℝ
axiom f220_obs_bar : f220_bar.mem f220_obs

lemma X_bounds : 3.3558e-4 < (62.7:ℝ) * onePlusZ * Tsun ∧
    (62.7:ℝ) * onePlusZ * Tsun < 3.3559e-4 := by
  unfold onePlusZ Tsun GMsun c
  constructor <;> norm_num

/-- The Kerr prediction for the (2,2,0) frequency at the central remnant mass
lies inside the measured bar. -/
theorem f220_within_error_bar : f220_bar.mem (fPred w220 62.7) := by
  obtain ⟨h1, h2⟩ := X_bounds
  set X := (62.7:ℝ) * onePlusZ * Tsun with hX
  have hXpos : 0 < X := by linarith
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hden : 0 < 2 * Real.pi * X := by positivity
  unfold fPred
  rw [← hX]
  refine ⟨?_, ?_⟩
  · show (241:ℝ) ≤ w220 / (2 * Real.pi * X)
    rw [le_div_iff₀ hden]
    have : Real.pi * X < 3.15 * 3.3559e-4 := by
      have := mul_lt_mul hp2 h2.le hXpos (by norm_num)
      linarith
    unfold w220; nlinarith
  · show w220 / (2 * Real.pi * X) ≤ (253:ℝ)
    rw [div_le_iff₀ hden]
    have : 3.14 * 3.3558e-4 < Real.pi * X := by
      have := mul_lt_mul hp1 h1.le (by norm_num) (by linarith)
      linarith
    unfold w220; nlinarith

/-- The predicted damping rate is inside the measured bar (no π needed). -/
theorem gamma220_within_error_bar : gamma220_bar.mem (gammaPred w220 Q220 62.7) := by
  unfold gammaPred w220 Q220 onePlusZ Tsun GMsun c gamma220_bar
  constructor <;> norm_num

/-- A non-spinning (Schwarzschild) remnant of the same mass would ring at
about 177 Hz, below the measured bar: the remnant must spin. -/
theorem schwarzschild_excluded : fPred w220_schw 62.7 < f220_bar.lo := by
  obtain ⟨h1, h2⟩ := X_bounds
  set X := (62.7:ℝ) * onePlusZ * Tsun with hX
  have hXpos : 0 < X := by linarith
  have hp1 := Real.pi_gt_d2
  have hden : 0 < 2 * Real.pi * X := by positivity
  unfold fPred
  rw [← hX]
  show w220_schw / (2 * Real.pi * X) < (241:ℝ)
  rw [div_lt_iff₀ hden]
  have : 3.14 * 3.3558e-4 < Real.pi * X := by
    have := mul_lt_mul hp1 h1.le (by norm_num) (by linarith)
    linarith
  unfold w220_schw; nlinarith

/-- Eikonal limit: `f(r)/r² = (r - 2)/r³ ≤ 1/27` for all `r > 0` (units `M = 1`),
with equality at the photon sphere `r = 3`. -/
theorem photon_sphere_max (r : ℝ) (hr : 0 < r) : (r - 2) / r ^ 3 ≤ 1 / 27 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg (sq_nonneg (r - 3)) (by linarith : (0:ℝ) ≤ r + 6)]

theorem photon_sphere_value : ((3:ℝ) - 2) / 3 ^ 3 = 1 / 27 := by norm_num

/-- Hawking's area theorem for GW250114, for every value inside the reported
bars: `M_f² (1 + √(1-χ_f²)) > 2 (m1² + m2²)`, the right side being the largest
possible initial area (spin only lowers `1 + √(1-χ²) ≤ 2`).  Units `8π(GM☉/c²)²`. -/
theorem area_increase (Mf chi m1 m2 : ℝ) (hM : Mf_bar.mem Mf) (hc : chi_bar.mem chi)
    (h1 : m1_bar.mem m1) (h2 : m2_bar.mem m2) :
    2 * (m1 ^ 2 + m2 ^ 2) < Mf ^ 2 * (1 + Real.sqrt (1 - chi ^ 2)) := by
  obtain ⟨hM1, hM2⟩ := hM
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨ha1, ha2⟩ := h1
  obtain ⟨hb1, hb2⟩ := h2
  simp only [Mf_bar, chi_bar, m1_bar, m2_bar] at *
  have hs : (0.72:ℝ) < Real.sqrt (1 - chi ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hM' : (61.6:ℝ) ^ 2 ≤ Mf ^ 2 := by nlinarith
  have hm1 : m1 ^ 2 ≤ (34.8:ℝ) ^ 2 := by nlinarith
  have hm2 : m2 ^ 2 ≤ (33.0:ℝ) ^ 2 := by nlinarith
  nlinarith

/-- The same inequality holds for the measured (axiomatic) remnant mass. -/
theorem area_increase_obs (chi m1 m2 : ℝ) (hc : chi_bar.mem chi)
    (h1 : m1_bar.mem m1) (h2 : m2_bar.mem m2) :
    2 * (m1 ^ 2 + m2 ^ 2) < Mf_obs ^ 2 * (1 + Real.sqrt (1 - chi ^ 2)) :=
  area_increase Mf_obs chi m1 m2 Mf_obs_bar hc h1 h2

end WikiPhysics.BlackHoleRingdown
