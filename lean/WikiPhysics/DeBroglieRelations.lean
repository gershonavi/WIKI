import WikiPhysics.Basic

/-!
# De Broglie relations (יחסי דה ברויי)

* **Experimental axiom.** Davisson and Germer (1927): 54 eV electrons at normal incidence on a
  Ni(111) surface (surface row spacing `d = 2.15 Å`) give a diffraction maximum at
  `θ = 50°` from the incident beam. The bar `±2°` is **ours** (a comfortable margin around the
  reported peak), not a published uncertainty.
* **Theory.** `λ = h / p` with the relativistic momentum `p² = 2 m_e K + K²/c²`, `K = 54 eV`,
  and the surface-grating condition `d sin θ = λ`. The predicted angle is
  `θ = arcsin(λ/d) ≈ 50.9°`. `dg_within_error_bar` proves it lies in the bar
  (the sines of 48° and 52° are bounded with `sin x < x`, `x - x³/4 < sin x`,
  `1 - x²/2 ≤ cos x` around 45°). `photon_no_peak` proves that a photon of the same energy
  (λ = hc/E ≈ 23 nm > d) could not give any first-order maximum at all.
* **Constants.** h, e, c exact (SI); m_e (from `Basic`) and m_n are CODATA 2022 axioms with
  their published bars.
* **Exact algebra.** `ħ ω = h f`; `v_ph · v = c²` for `E = γ m c²`, `p = γ m v`;
  `dE/dp = p c² / E` (with `HasDerivAt`) and `p c²/E = v`; `(pc)² = K² + 2 K m c²`;
  `λ_dB / λ_C = 1/(γ β)` and `γ β = 1` when `β² = 1/2`.
* **Arithmetic.** λ(54 eV electron) ∈ (1.6688, 1.6690) Å; λ(2200 m/s neutron) ∈
  (1.7981, 1.7983) Å; λ(C60, 220 m/s) ∈ (2.51, 2.53) pm; the electron Compton wavelength
  ∈ (2.426310, 2.426311) pm; the kinetic energy at which `λ_dB = λ_C` is ∈ (211.6, 211.7) keV.
* **Not checked.** The inner-potential (refraction) correction of the Davisson–Germer angle,
  the Bragg-law analysis of their other peaks, and the C60 grating geometry are not computed here.
-/

namespace WikiPhysics.DeBroglieRelations
open WikiPhysics

noncomputable section

/-! ## Exact relations -/

/-- `ħ ω = h f` with `ħ = h/2π`, `ω = 2π f`. -/
theorem hbar_omega (hp f : ℝ) : hp / (2 * Real.pi) * (2 * Real.pi * f) = hp * f := by
  have := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

/-- Phase velocity `E/p` times particle velocity `v` equals `c²`. -/
theorem phase_times_velocity (γ m v cc : ℝ) (hγ : γ ≠ 0) (hm : m ≠ 0) (hv : v ≠ 0) :
    (γ * m * cc ^ 2) / (γ * m * v) * v = cc ^ 2 := by
  first | (field_simp; ring) | field_simp

/-- `dE/dp = p c² / E` for `E(p) = √(p² c² + m² c⁴)`. -/
theorem group_velocity (m cc p : ℝ) (hm : 0 < m) (hc : 0 < cc) :
    HasDerivAt (fun q => Real.sqrt (q ^ 2 * cc ^ 2 + m ^ 2 * cc ^ 4))
      (p * cc ^ 2 / Real.sqrt (p ^ 2 * cc ^ 2 + m ^ 2 * cc ^ 4)) p := by
  have hq : 0 < m ^ 2 * cc ^ 4 := mul_pos (pow_pos hm 2) (pow_pos hc 4)
  have hpos : 0 < p ^ 2 * cc ^ 2 + m ^ 2 * cc ^ 4 := by
    have : 0 ≤ p ^ 2 * cc ^ 2 := by positivity
    linarith
  have hs : Real.sqrt (p ^ 2 * cc ^ 2 + m ^ 2 * cc ^ 4) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1 : HasDerivAt (fun q : ℝ => q ^ 2 * cc ^ 2 + m ^ 2 * cc ^ 4) (2 * p * cc ^ 2) p := by
    have := (((hasDerivAt_id' p).pow 2).mul_const (cc ^ 2)).add_const (m ^ 2 * cc ^ 4)
    convert this using 1
    first | ring | norm_num | (norm_num; ring) | (simp; ring)
  have h2 := h1.sqrt hpos.ne'
  convert h2 using 1
  first | (field_simp; ring) | field_simp

/-- With `E = γ m c²` and `p = γ m v`, the group velocity `p c²/E` is `v`. -/
theorem group_is_v (γ m v cc : ℝ) (hγ : γ ≠ 0) (hm : m ≠ 0) (hc : cc ≠ 0) :
    (γ * m * v) * cc ^ 2 / (γ * m * cc ^ 2) = v := by
  first | (field_simp; ring) | field_simp

/-- `E = K + mc²` and `E² = (pc)² + (mc²)²` give `(pc)² = K² + 2 K m c²`. -/
theorem momentum_from_K (K M : ℝ) : (K + M) ^ 2 - M ^ 2 = K ^ 2 + 2 * K * M := by ring

/-- `λ_dB / λ_C = (h/(γ m v)) / (h/(m c)) = 1/(γ β)` with `β = v/c`. -/
theorem dB_over_compton (hp γ m v cc : ℝ) (hh : hp ≠ 0) (hγ : γ ≠ 0) (hm : m ≠ 0)
    (hv : v ≠ 0) (hc : cc ≠ 0) :
    (hp / (γ * m * v)) / (hp / (m * cc)) = 1 / (γ * (v / cc)) := by
  first | (field_simp; ring) | field_simp

/-- At `β² = 1/2`: `(γ β)² = β²/(1 - β²) = 1`. -/
theorem gamma_beta_one (β : ℝ) (hb : β ^ 2 = 1 / 2) : β ^ 2 / (1 - β ^ 2) = 1 := by
  rw [hb]; norm_num

/-! ## Davisson–Germer -/

/-- `p²` for a 54 eV electron, `2 m K + K²/c²` (SI). -/
def X54 : ℝ := 2 * m_e * (e * 54) + (e * 54) ^ 2 / c ^ 2

/-- De Broglie wavelength of a 54 eV electron, m. -/
def lam54 : ℝ := h / Real.sqrt X54

/-- Ni(111) surface row spacing, m. -/
def dNi : ℝ := 2.15e-10

theorem X54_bounds : (1.5763e-47 : ℝ) < X54 ∧ X54 < 1.5764e-47 := by
  have hm := m_e_bar
  unfold X54 e c
  constructor <;> nlinarith [hm.1, hm.2]

theorem sqrtX54_bounds : (3.9701e-24 : ℝ) < Real.sqrt X54 ∧ Real.sqrt X54 < 3.9705e-24 := by
  obtain ⟨x1, x2⟩ := X54_bounds
  constructor
  · have h := Real.sqrt_lt_sqrt (by norm_num) (show (3.9701e-24 : ℝ) ^ 2 < X54 by
      have : (3.9701e-24 : ℝ) ^ 2 < 1.5763e-47 := by norm_num
      linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  · have h := Real.sqrt_lt_sqrt (by linarith) (show X54 < (3.9705e-24 : ℝ) ^ 2 by
      have : (1.5764e-47 : ℝ) < 3.9705e-24 ^ 2 := by norm_num
      linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h

theorem lam54_bounds : (1.6688e-10 : ℝ) < lam54 ∧ lam54 < 1.6690e-10 := by
  obtain ⟨s1, s2⟩ := sqrtX54_bounds
  have hs : 0 < Real.sqrt X54 := by linarith
  unfold lam54 h
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-- `sin θ = λ/d` for the first-order maximum. -/
def ratio : ℝ := lam54 / dNi

theorem ratio_bounds : (0.7761 : ℝ) < ratio ∧ ratio < 0.7763 := by
  obtain ⟨l1, l2⟩ := lam54_bounds
  unfold ratio dNi
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem sqrt2_bounds : (1.41421 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  constructor
  · have h := Real.sqrt_lt_sqrt (by norm_num) (show (1.41421 : ℝ) ^ 2 < 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  · have h := Real.sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) < 1.41422 ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h

/-- `sin 48° < 0.745`. -/
theorem sin48_upper : Real.sin (48 * Real.pi / 180) < 0.745 := by
  obtain ⟨q1, q2⟩ := sqrt2_bounds
  have p2 := Real.pi_lt_d4
  have hδ : 0 < Real.pi / 60 := by positivity
  rw [show 48 * Real.pi / 180 = Real.pi / 4 + Real.pi / 60 by ring, Real.sin_add,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hA : Real.sqrt 2 / 2 * Real.cos (Real.pi / 60) ≤ Real.sqrt 2 / 2 := by
    have := Real.cos_le_one (Real.pi / 60)
    have : 0 ≤ Real.sqrt 2 / 2 := by positivity
    nlinarith
  have hB : Real.sqrt 2 / 2 * Real.sin (Real.pi / 60) ≤ Real.sqrt 2 / 2 * (Real.pi / 60) :=
    mul_le_mul_of_nonneg_left (Real.sin_lt hδ).le (by positivity)
  have hC : Real.sqrt 2 / 2 * (Real.pi / 60) < 0.70711 * 0.05236 := by
    have := mul_lt_mul'' (show Real.sqrt 2 / 2 < 0.70711 by linarith)
      (show Real.pi / 60 < 0.05236 by linarith) (by positivity) (by positivity)
    linarith
  linarith

/-- `sin 52° > 0.787`. -/
theorem sin52_lower : (0.787 : ℝ) < Real.sin (52 * Real.pi / 180) := by
  obtain ⟨q1, q2⟩ := sqrt2_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  rw [show 52 * Real.pi / 180 = Real.pi / 4 + 7 * Real.pi / 180 by ring, Real.sin_add,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  set δ := 7 * Real.pi / 180 with hδdef
  have d1 : (0.1221 : ℝ) < δ := by rw [hδdef]; linarith
  have d2 : δ < 0.1222 := by rw [hδdef]; linarith
  have hsq : δ ^ 2 < 0.01494 := by nlinarith
  have hcube : δ ^ 3 < 0.00183 := by nlinarith
  have hc : (0.99253 : ℝ) < Real.cos δ := by
    have := Real.one_sub_sq_div_two_le_cos (x := δ)
    linarith
  have hs : (0.12164 : ℝ) < Real.sin δ := by
    have := Real.sin_gt_sub_cube (x := δ) (by linarith) (by linarith)
    linarith
  have hfac : Real.sqrt 2 / 2 * Real.cos δ + Real.sqrt 2 / 2 * Real.sin δ =
      Real.sqrt 2 / 2 * (Real.cos δ + Real.sin δ) := by ring
  rw [hfac]
  have := mul_lt_mul'' (show (0.707105 : ℝ) < Real.sqrt 2 / 2 by linarith)
    (show (1.11417 : ℝ) < Real.cos δ + Real.sin δ by linarith) (by norm_num) (by norm_num)
  linarith

/-- Predicted angle of the first-order maximum, degrees. -/
def theta_pred : ℝ := Real.arcsin ratio * 180 / Real.pi

/-- Measured angle of the Davisson–Germer maximum, degrees. -/
axiom theta_meas : ℝ
/-- 50° with **our** bar ±2°. -/
axiom theta_meas_bar : (pm 50 2).mem theta_meas

theorem theta_pred_bounds : (48 : ℝ) < theta_pred ∧ theta_pred < 52 := by
  obtain ⟨r1, r2⟩ := ratio_bounds
  have hpi := Real.pi_pos
  have harc : Real.arcsin ratio ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin ratio, Real.arcsin_le_pi_div_two ratio⟩
  have hsin : Real.sin (Real.arcsin ratio) = ratio := Real.sin_arcsin (by linarith) (by linarith)
  have h48 : (48 * Real.pi / 180) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have h52 : (52 * Real.pi / 180) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have a1 : 48 * Real.pi / 180 < Real.arcsin ratio := by
    apply (Real.strictMonoOn_sin.lt_iff_lt h48 harc).1
    rw [hsin]; have := sin48_upper; linarith
  have a2 : Real.arcsin ratio < 52 * Real.pi / 180 := by
    apply (Real.strictMonoOn_sin.lt_iff_lt harc h52).1
    rw [hsin]; have := sin52_lower; linarith
  unfold theta_pred
  constructor
  · rw [lt_div_iff₀ hpi]; linarith
  · rw [div_lt_iff₀ hpi]; linarith

theorem dg_within_error_bar : |theta_pred - theta_meas| ≤ 4 := by
  obtain ⟨t1, t2⟩ := theta_pred_bounds
  obtain ⟨m1, m2⟩ := theta_meas_bar
  simp only [pm] at m1 m2
  rw [abs_le]; constructor <;> linarith

theorem theta_pred_in_bar : (pm 50 2).mem theta_pred := by
  obtain ⟨t1, t2⟩ := theta_pred_bounds
  show (50 : ℝ) - 2 ≤ theta_pred ∧ theta_pred ≤ 50 + 2
  constructor <;> linarith

/-- A photon of 54 eV has `λ = hc/E > d`, so `sin θ = λ/d` has no solution: no peak at all. -/
theorem photon_no_peak (θ : ℝ) : Real.sin θ ≠ h * c / (e * 54) / dNi := by
  have h1 : (1 : ℝ) < h * c / (e * 54) / dNi := by
    unfold h c e dNi; norm_num
  have h2 := Real.sin_le_one θ
  intro heq; linarith

/-! ## Other worked numbers -/

/-- Neutron mass, kg. -/
axiom m_n : ℝ
/-- CODATA 2022: m_n = 1.67492750056(85) × 10⁻²⁷ kg. -/
axiom m_n_bar : (pm 1.67492750056e-27 8.5e-37).mem m_n

theorem neutron_2200 :
    (1.7981e-10 : ℝ) < h / (m_n * 2200) ∧ h / (m_n * 2200) < 1.7983e-10 := by
  obtain ⟨a1, a2⟩ := m_n_bar
  simp only [pm] at a1 a2
  have hp : 0 < m_n * 2200 := by
    have : (0 : ℝ) < 1.67492750056e-27 - 8.5e-37 := by norm_num
    nlinarith
  unfold h
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- C60 (720 u, u = 1.66053906892 × 10⁻²⁷ kg) at 220 m/s: λ ≈ 2.52 pm. -/
theorem c60_220 :
    (2.51e-12 : ℝ) < h / (720 * 1.66053906892e-27 * 220) ∧
    h / (720 * 1.66053906892e-27 * 220) < 2.53e-12 := by
  unfold h
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem compton_electron :
    (2.426310e-12 : ℝ) < h / (m_e * c) ∧ h / (m_e * c) < 2.426311e-12 := by
  have hm := m_e_bar
  have hp : 0 < m_e * c := mul_pos m_e_pos (by unfold c; norm_num)
  unfold h
  constructor
  · rw [lt_div_iff₀ hp]; unfold c; nlinarith [hm.1, hm.2]
  · rw [div_lt_iff₀ hp]; unfold c; nlinarith [hm.1, hm.2]

/-- Kinetic energy `(√2 - 1) m c²` (in keV, m c² = 510.99895 keV) at which `λ_dB = λ_C`. -/
theorem crossover_energy :
    (211.6 : ℝ) < (Real.sqrt 2 - 1) * 510.99895 ∧ (Real.sqrt 2 - 1) * 510.99895 < 211.7 := by
  obtain ⟨q1, q2⟩ := sqrt2_bounds
  constructor <;> nlinarith

end

end WikiPhysics.DeBroglieRelations
