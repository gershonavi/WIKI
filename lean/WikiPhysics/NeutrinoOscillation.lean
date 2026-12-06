import WikiPhysics.Basic

/-!
# Neutrino oscillation (תנודות נייטרינו)

* Two-flavour amplitude: A = sc(e^{−iφ₂} − e^{−iφ₁}), |A|² = s²c²·|e^{−iφ₁} − e^{−iφ₂}|² and
  |e^{ia} − e^{ib}|² = (cos a − cos b)² + (sin a − sin b)² = 4 sin²((a − b)/2); 4s²c² = sin²2θ.
* Mass splittings: Δm²₁₂ + Δm²₂₃ + Δm²₃₁ = 0.
* Coupled pendulums: the matrix [[ω₀² + κ, −κ], [−κ, ω₀² + κ]] has normal modes (1, 1) with ω₀² and
  (1, −1) with ω₀² + 2κ.
* MSW resonance in the solar core: E_res = Δm² cos 2θ / (2V), V = √2 G_F n_e ≈ 7.6·10⁻¹² eV,
  Δm² = 7.5·10⁻⁵ eV², cos 2θ₁₂ ≈ 0.38 ⇒ E_res ≈ 1.9 MeV.
* Super-Kamiokande 1998, multi-GeV μ-like up/down asymmetry A = (U − D)/(U + D) = −0.296 ± 0.048 ± 0.01;
  bar ±0.049 (quadrature). Maximal mixing with averaged up-going survival ½: A = (½ − 1)/(½ + 1) = −1/3,
  inside. No oscillation (A = 0) excluded.
* SNO: φ_CC/φ_NC = 0.301 ± 0.033. Adiabatic MSW at high energy predicts sin²θ₁₂ ∈ [0.29, 0.32]: inside.
  Averaged vacuum oscillation 1 − ½ sin²2θ₁₂ = 1 − 2s(1 − s) ≥ 0.56: excluded. No oscillation (1): excluded.
-/

namespace WikiPhysics.NeutrinoOscillation

open Real

theorem phase_difference (a b : ℝ) :
    (cos a - cos b) ^ 2 + (sin a - sin b) ^ 2 = 4 * sin ((a - b) / 2) ^ 2 := by
  have h1 := cos_sq_add_sin_sq a
  have h2 := cos_sq_add_sin_sq b
  have h3 : cos (a - b) = cos a * cos b + sin a * sin b := cos_sub a b
  have h4 : cos (a - b) = 1 - 2 * sin ((a - b) / 2) ^ 2 := by
    have h := cos_two_mul ((a - b) / 2)
    have h5 := sin_sq_add_cos_sq ((a - b) / 2)
    rw [show 2 * ((a - b) / 2) = a - b by ring] at h
    linarith
  linear_combination h1 + h2 + 2 * h3 - 2 * h4

theorem amplitude_factor (θ : ℝ) : 4 * sin θ ^ 2 * cos θ ^ 2 = sin (2 * θ) ^ 2 := by
  rw [sin_two_mul]; ring

theorem splittings_sum (m1 m2 m3 : ℝ) : (m1 ^ 2 - m2 ^ 2) + (m2 ^ 2 - m3 ^ 2) + (m3 ^ 2 - m1 ^ 2) = 0 := by ring

theorem pendulum_modes (w κ : ℝ) :
    ((w + κ) * 1 + (-κ) * 1 = w * 1 ∧ (-κ) * 1 + (w + κ) * 1 = w * 1) ∧
    ((w + κ) * 1 + (-κ) * (-1) = (w + 2 * κ) * 1 ∧ (-κ) * 1 + (w + κ) * (-1) = (w + 2 * κ) * (-1)) := by
  refine ⟨⟨by ring, by ring⟩, by ring, by ring⟩

theorem msw_resonance : 1.8e6 < (7.5e-5 : ℝ) * 0.38 / (2 * 7.6e-12) ∧ (7.5e-5 : ℝ) * 0.38 / (2 * 7.6e-12) < 1.95e6 := by
  constructor <;> norm_num

/-! ## Super-Kamiokande 1998 -/

axiom asym : ℝ
axiom asym_bar : (pm (-0.296) 0.049).mem asym

theorem maximal_mixing_within_error_bar : (pm (-0.296) 0.049).mem ((1 / 2 - 1) / (1 / 2 + 1)) := by
  unfold Bar.mem pm; norm_num

theorem no_oscillation_excluded : ¬ (pm (-0.296) 0.049).mem 0 := by
  unfold Bar.mem pm; norm_num

/-! ## SNO -/

axiom ratio : ℝ
axiom ratio_bar : (pm 0.301 0.033).mem ratio

theorem msw_within_error_bar (s : ℝ) (h1 : 0.29 ≤ s) (h2 : s ≤ 0.32) : (pm 0.301 0.033).mem s := by
  unfold Bar.mem pm; constructor <;> linarith

theorem vacuum_average_excluded (s : ℝ) (h1 : 0.29 ≤ s) (h2 : s ≤ 0.32) :
    ¬ (pm 0.301 0.033).mem (1 - 2 * s * (1 - s)) := by
  unfold Bar.mem pm; rintro ⟨_, h⟩
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (show (0 : ℝ) ≤ 0.68 - s by linarith)]

theorem no_solar_oscillation_excluded : ¬ (pm 0.301 0.033).mem 1 := by
  unfold Bar.mem pm; norm_num

/-! ## Worked examples (rule 2א) -/

/-- Daya Bay far hall: L = 1.65 km, E = 4 MeV, Δm²₃₁ = 2.5·10⁻³ eV². -/
theorem dayabay_phase : (1.30 : ℝ) < 1.27 * 2.5e-3 * 1.65 / 0.004 ∧ 1.27 * 2.5e-3 * 1.65 / 0.004 < (1.32 : ℝ) := by
  norm_num

/-- T2K: L = 295 km, E = 0.6 GeV puts the first oscillation maximum within 0.02 rad of π/2. -/
theorem t2k_near_maximum : |1.27 * 2.5e-3 * 295 / 0.6 - Real.pi / 2| < 0.02 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  rw [abs_lt]; constructor <;> nlinarith

/-- Down-going atmospheric ν_μ (L = 15 km, E = 1 GeV): the conversion probability is below 0.0023. -/
theorem downgoing_small : Real.sin (1.27 * 2.5e-3 * 15 / 1) ^ 2 < 0.0023 := by
  have h0 : (0 : ℝ) ≤ 1.27 * 2.5e-3 * 15 / 1 := by norm_num
  have hpi := Real.pi_gt_three
  have hs0 : 0 ≤ Real.sin (1.27 * 2.5e-3 * 15 / 1) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by norm_num; linarith)
  have hs := Real.sin_le h0
  have : Real.sin (1.27 * 2.5e-3 * 15 / 1) ^ 2 ≤ (1.27 * 2.5e-3 * 15 / 1) ^ 2 := pow_le_pow_left₀ hs0 hs 2
  have : ((1.27 : ℝ) * 2.5e-3 * 15 / 1) ^ 2 < 0.0023 := by norm_num
  linarith

/-- MSW resonance for 10 MeV solar neutrinos needs ρ·Y_e between 19 and 20 g/cm³
    (V = 7.63·10⁻¹⁴ eV per g/cm³ of ρY_e). -/
theorem msw_density_10MeV : (19 : ℝ) < 7.5e-5 * 0.39 / (2 * 1e7 * 7.63e-14) ∧
    7.5e-5 * 0.39 / (2 * 1e7 * 7.63e-14) < (20 : ℝ) := by norm_num

/-- For 1 MeV the resonance needs 190–200 g/cm³, above the solar core's ρY_e ≈ 100. -/
theorem msw_density_1MeV : (100 : ℝ) < 7.5e-5 * 0.39 / (2 * 1e6 * 7.63e-14) := by norm_num

end WikiPhysics.NeutrinoOscillation
