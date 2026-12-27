import WikiPhysics.Basic

/-!
# Event Horizon Telescope (טלסקופ אופק האירועים)

Checks of the derivations and worked numbers in the article.

Theory (exact algebra, no data):
* `photon_potential_le`: for a Schwarzschild black hole (G = c = 1) the photon potential
  `(r − 2M)/r³ = (1 − 2M/r)/r²` never exceeds `1/(27M²)`, because
  `1/(27M²) − (r − 2M)/r³ = (r − 3M)²(r + 6M)/(27M²r³) ≥ 0`;
  `photon_potential_at_3M`: the maximum is attained at the photon sphere `r = 3M`.
  Hence the critical impact parameter is `b_c = √27 M` and the shadow diameter is `2√27 M`.
* `sqrt27_bounds`: `5.196 ≤ √27 ≤ 5.197`; `shadow_over_horizon`: the shadow diameter
  `2√27 M` is between 2.59 and 2.60 times the horizon diameter `4M`.

Worked numbers (pure arithmetic):
* `resolution_230GHz`: λ/B with λ = 1.3 mm, B = 10 700 km is between 25.0 and 25.1 µas.
* `coherence_time_budget`: a clock error that shifts the phase at 230 GHz by one radian is
  `1/(2π·230 GHz)` < 0.70 ps (uses `Real.pi_gt_d4`).
* `tg_M87`, `tg_SgrA`: GM/c³ for 6.5 × 10⁹ and 4.297 × 10⁶ solar masses (with GM_⊙/c³ =
  4.9255 µs) is about 8.9 h and about 21 s.

Experiment (two axioms; values quoted from memory of the EHT papers, bars as published):
* `thetaG_M87` ∈ [3.4, 4.2] µas: the angular gravitational radius GM/(c²D) of M87* fitted by the
  EHT (2019, paper VI), 3.8 ± 0.4 µas.
  - `stellar_within_error_bar`: the stellar-dynamics mass 6.6 × 10⁹ M_⊙ at 17.9 Mpc
    (Gebhardt et al. 2011; their own bars not propagated) gives θ_g ∈ (3.63, 3.65) µas, inside.
  - `gas_outside_error_bar`: the gas-dynamics mass 3.5 × 10⁹ M_⊙ at the same distance
    (Walsh et al. 2013) gives θ_g < 1.94 µas, outside the bar.
* `ringSgrA` ∈ [49.5, 54.1] µas: ring diameter of Sgr A* (EHT 2022), 51.8 ± 2.3 µas.
  - `sgrA_within_error_bar`: the Schwarzschild shadow 2√27·GM/(c²D) with the stellar-orbit
    mass 4.297 × 10⁶ M_⊙ and distance 8.277 kpc (GRAVITY 2022, quoted from memory, bars not
    propagated) is inside the bar.
  - `no_bending_excluded`: a black disc of only the horizon size 4GM/(c²D) would be < 20.6 µas,
    outside the bar.
Not checked: the Kerr (spin) corrections, the calibration factor between the bright ring and
the shadow edge (a few per cent, from simulations), and the image reconstruction itself.
GM_⊙/c² = 1476.625 m, 1 pc = 3.0857 × 10¹⁶ m, 1 rad = 206264.806 × 10⁶ µas are rounded inputs.
-/

namespace WikiPhysics.EventHorizonTelescope

noncomputable section

/-- Photon potential `(1 − 2M/r)/r²`, written as `(r − 2M)/r³`. -/
def Vph (M r : ℝ) : ℝ := (r - 2 * M) / r ^ 3

theorem photon_potential_gap (M r : ℝ) (hM : 0 < M) (hr : 0 < r) :
    1 / (27 * M ^ 2) - Vph M r = (r - 3 * M) ^ 2 * (r + 6 * M) / (27 * M ^ 2 * r ^ 3) := by
  have hM' : M ≠ 0 := hM.ne'
  have hr' : r ≠ 0 := hr.ne'
  unfold Vph
  field_simp
  ring

theorem photon_potential_le (M r : ℝ) (hM : 0 < M) (hr : 0 < r) :
    Vph M r ≤ 1 / (27 * M ^ 2) := by
  have h := photon_potential_gap M r hM hr
  have hnn : 0 ≤ (r - 3 * M) ^ 2 * (r + 6 * M) / (27 * M ^ 2 * r ^ 3) := by
    apply div_nonneg
    · exact mul_nonneg (sq_nonneg _) (by linarith)
    · positivity
  linarith

theorem photon_potential_at_3M (M : ℝ) (hM : 0 < M) : Vph M (3 * M) = 1 / (27 * M ^ 2) := by
  have hM' : M ≠ 0 := hM.ne'
  unfold Vph
  field_simp
  ring

theorem sqrt27_bounds : (5.196 : ℝ) ≤ Real.sqrt 27 ∧ Real.sqrt 27 ≤ 5.197 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- Shadow diameter `2√27 M` over horizon diameter `4M`. -/
theorem shadow_over_horizon : (2.59 : ℝ) ≤ 2 * Real.sqrt 27 / 4 ∧ 2 * Real.sqrt 27 / 4 ≤ 2.60 := by
  obtain ⟨h1, h2⟩ := sqrt27_bounds
  constructor <;> linarith

/-- microarcseconds per radian. -/
def muasPerRad : ℝ := 206264.806e6

theorem resolution_230GHz :
    (25.0 : ℝ) < 1.3e-3 / 1.07e7 * muasPerRad ∧ 1.3e-3 / 1.07e7 * muasPerRad < 25.1 := by
  unfold muasPerRad; constructor <;> norm_num

theorem coherence_time_budget : 1 / (2 * Real.pi * 230e9) < (0.70e-12 : ℝ) := by
  have hp := Real.pi_gt_d4
  rw [div_lt_iff₀ (by positivity)]
  have e : (0.70e-12 : ℝ) * (2 * Real.pi * 230e9) = 0.322 * Real.pi := by ring
  rw [e]
  linarith

theorem tg_M87 : (8.8 : ℝ) < 6.5e9 * 4.9255e-6 / 3600 ∧ 6.5e9 * 4.9255e-6 / 3600 < (9.0 : ℝ) := by
  constructor <;> norm_num

theorem tg_SgrA : (21 : ℝ) < 4.297e6 * 4.9255e-6 ∧ 4.297e6 * 4.9255e-6 < (21.3 : ℝ) := by
  constructor <;> norm_num

/-- Angular gravitational radius GM/(c²D) in µas, mass in solar masses, distance in pc. -/
def thetaG (Msun Dpc : ℝ) : ℝ := Msun * 1476.625 / (Dpc * 3.0857e16) * muasPerRad

/-! ### M87* -/

def barM87 : Bar := pm 3.8 0.4

axiom thetaG_M87 : ℝ
axiom thetaG_M87_measured : barM87.mem thetaG_M87

theorem stellar_value : (3.63 : ℝ) < thetaG 6.6e9 17.9e6 ∧ thetaG 6.6e9 17.9e6 < 3.65 := by
  unfold thetaG muasPerRad; constructor <;> norm_num

theorem stellar_within_error_bar : barM87.mem (thetaG 6.6e9 17.9e6) := by
  obtain ⟨h1, h2⟩ := stellar_value
  unfold barM87 pm Bar.mem; constructor <;> linarith

theorem gas_outside_error_bar : thetaG 3.5e9 17.9e6 < barM87.lo := by
  unfold thetaG muasPerRad barM87 pm; norm_num

/-! ### Sgr A* -/

def barSgrA : Bar := pm 51.8 2.3

axiom ringSgrA : ℝ
axiom ringSgrA_measured : barSgrA.mem ringSgrA

theorem sgrA_thetaG : (5.12 : ℝ) < thetaG 4.297e6 8277 ∧ thetaG 4.297e6 8277 < 5.13 := by
  unfold thetaG muasPerRad; constructor <;> norm_num

theorem sgrA_within_error_bar : barSgrA.mem (2 * Real.sqrt 27 * thetaG 4.297e6 8277) := by
  obtain ⟨s1, s2⟩ := sqrt27_bounds
  obtain ⟨t1, t2⟩ := sgrA_thetaG
  have hlo : (2 * 5.196 * 5.12 : ℝ) ≤ 2 * Real.sqrt 27 * thetaG 4.297e6 8277 := by
    have : (0 : ℝ) ≤ Real.sqrt 27 := Real.sqrt_nonneg _
    nlinarith
  have hhi : 2 * Real.sqrt 27 * thetaG 4.297e6 8277 ≤ (2 * 5.197 * 5.13 : ℝ) := by
    have : (0 : ℝ) ≤ Real.sqrt 27 := Real.sqrt_nonneg _
    nlinarith
  unfold barSgrA pm Bar.mem
  constructor
  · norm_num at hlo ⊢; linarith
  · norm_num at hhi ⊢; linarith

theorem no_bending_excluded : 4 * thetaG 4.297e6 8277 < barSgrA.lo := by
  obtain ⟨t1, t2⟩ := sgrA_thetaG
  unfold barSgrA pm
  norm_num
  linarith

end

end WikiPhysics.EventHorizonTelescope
