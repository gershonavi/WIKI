import WikiPhysics.Basic

/-!
# Absorption coefficient (מקדם בליעה)

Checks of the derivations and worked numbers in the article.

No experimental axiom: the article derives relations (absorption from the extinction index,
the Lorentzian line, stimulated-emission correction, two-thickness measurement) and illustrates
them with material constants that are quoted only as approximate values (from memory), so no
error bar is claimed for them.

Exact relations:
* `intensity_from_kappa`: |E|² of a plane wave with extinction index κ is e^{−2κωz/c}, so the
  intensity absorption coefficient is α = 2κω/c (checked as an identity of exponents).
* `alpha_from_kappa_lambda`: 2κω/c = 4πκ/λ₀ when ω = 2πc/λ₀.
* `lorentz_peak`, `lorentz_half`, `lorentz_le_peak`: the near-resonance line in the normalised
  form 1/(1 + 4Δ²/γ²) equals 1 at Δ = 0, never exceeds 1, and is 1/2 at Δ = ±γ/2 (FWHM = γ).
* `stim_upper`, `stim_lower`: x/(1 + x) ≤ 1 − e^{−x} ≤ x for x ≥ 0 (from 1 + x ≤ eˣ);
  `stim_10GHz`: at 10 GHz and 300 K (exact SI h, k_B) the factor lies in (0.00159, 0.00160).
* `two_thickness`: α = ln(T₁/T₂)/(d₂ − d₁) removes the (equal) surface losses R:
  if Tᵢ = R·e^{−α dᵢ} then the formula returns α.
* `cross_sections_agree`: for the Na D₂ line, the classical oscillator value f e² τ/(ε₀ m c)
  (f = 0.641, τ = 16.24 ns, rounded constants) and the quantum value (g₂/g₁) λ²/(2π) = λ²/π
  (λ = 589 nm) both lie in (1.10, 1.11) × 10⁻¹³ m².

Worked numbers:
* `si_633`: 4π·0.019/633 nm ∈ (3.7, 3.8) × 10⁵ m⁻¹.
* `seawater_alpha_sq`: α² = 2ωμ₀σ for 10 kHz and σ = 4.8 S/m, μ₀ = 4π × 10⁻⁷, lies in
  (0.86², 0.88²) m⁻².
* `molar_example`: ln 10 · ε c with ε = 10⁴ L mol⁻¹ cm⁻¹ and c = 10⁻⁵ mol/L is in (0.230, 0.231) cm⁻¹
  (ln 10 ∈ (2.302, 2.303) from `Real.log_two_*` and 1000 = 2¹⁰ · 1000/1024).
-/

namespace WikiPhysics.AbsorptionCoefficientOptics

noncomputable section

theorem intensity_from_kappa (κ ω z c : ℝ) :
    Real.exp (-(κ * ω * z / c)) ^ 2 = Real.exp (-(2 * κ * ω / c) * z) := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem alpha_from_kappa_lambda (κ c lam : ℝ) (hc : c ≠ 0) (hl : lam ≠ 0) :
    2 * κ * (2 * Real.pi * c / lam) / c = 4 * Real.pi * κ / lam := by
  first | (field_simp; ring) | field_simp

/-- Normalised Lorentzian absorption line, detuning in units of γ. -/
def lor (d : ℝ) : ℝ := 1 / (1 + 4 * d ^ 2)

theorem lorentz_peak : lor 0 = 1 := by unfold lor; norm_num
theorem lorentz_half : lor (1 / 2) = 1 / 2 ∧ lor (-1 / 2) = 1 / 2 := by
  unfold lor; constructor <;> norm_num
theorem lorentz_le_peak (d : ℝ) : lor d ≤ 1 := by
  unfold lor
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg d]

theorem stim_upper (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  have := Real.add_one_le_exp (-x); linarith

theorem stim_lower (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-x) := Real.exp_pos _
  have h4 : (1 + x) * Real.exp (-x) ≤ 1 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- h ν / (k_B T) at 10 GHz, 300 K. -/
def x10 : ℝ := h * 1e10 / (kB * 300)

theorem x10_bounds : (0.0015997 : ℝ) < x10 ∧ x10 < 0.0015998 := by
  unfold x10 h kB; constructor <;> norm_num

theorem stim_10GHz : (0.00159 : ℝ) < 1 - Real.exp (-x10) ∧ 1 - Real.exp (-x10) < 0.00160 := by
  obtain ⟨a, b⟩ := x10_bounds
  have hu := stim_upper x10
  have hl := stim_lower x10 (by linarith)
  constructor
  · have : (0.00159 : ℝ) < x10 / (1 + x10) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    linarith
  · linarith

theorem two_thickness (R α d1 d2 : ℝ) (hR : 0 < R) (hd : d1 < d2) :
    Real.log ((R * Real.exp (-α * d1)) / (R * Real.exp (-α * d2))) / (d2 - d1) = α := by
  have hne : d2 - d1 ≠ 0 := by linarith
  rw [mul_div_mul_left _ _ hR.ne', ← Real.exp_sub, Real.log_exp]
  first | (field_simp; ring) | field_simp

theorem cross_sections_agree :
    (1.10e-13 : ℝ) < 0.641 * (1.602176634e-19) ^ 2 * 16.24e-9 / (8.8541878128e-12 * 9.1093837e-31 * 299792458) ∧
    0.641 * (1.602176634e-19) ^ 2 * 16.24e-9 / (8.8541878128e-12 * 9.1093837e-31 * 299792458) < (1.11e-13 : ℝ) ∧
    (1.10e-13 : ℝ) < (589e-9) ^ 2 / Real.pi ∧ (589e-9 : ℝ) ^ 2 / Real.pi < 1.11e-13 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem si_633 : (3.7e5 : ℝ) < 4 * Real.pi * 0.019 / 633e-9 ∧ 4 * Real.pi * 0.019 / 633e-9 < (3.8e5 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem seawater_alpha_sq :
    (0.86 : ℝ) ^ 2 < 2 * (2 * Real.pi * 1e4) * (4 * Real.pi * 1e-7) * 4.8 ∧
    2 * (2 * Real.pi * 1e4) * (4 * Real.pi * 1e-7) * 4.8 < (0.88 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have l : (3.1415 : ℝ) * 3.1415 < Real.pi * Real.pi := by nlinarith
  have u : Real.pi * Real.pi < (3.1416 : ℝ) * 3.1416 := by nlinarith
  constructor <;> nlinarith

/-- `ln 10` from `ln 2` and `1000 = 1024 · (1000/1024)` (same proof as in `DistanceModulus`). -/
theorem ln10_bounds : (2.302 : ℝ) < Real.log 10 ∧ Real.log 10 < 2.303 := by
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have hr : (0 : ℝ) < 1000 / 1024 := by norm_num
  have u := Real.log_le_sub_one_of_pos hr
  have l := Real.one_sub_inv_le_log_of_pos hr
  have u' : Real.log (1000 / 1024) ≤ -0.0234375 := by
    have : (1000 : ℝ) / 1024 - 1 = -0.0234375 := by norm_num
    linarith
  have l' : (-0.024 : ℝ) ≤ Real.log (1000 / 1024) := by
    have : (1 : ℝ) - (1000 / 1024)⁻¹ = -0.024 := by norm_num
    linarith
  have h3 : 3 * Real.log 10 = 10 * Real.log 2 + Real.log (1000 / 1024) := by
    calc 3 * Real.log 10 = Real.log ((10 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
      _ = Real.log ((2 : ℝ) ^ 10 * (1000 / 1024)) := by norm_num
      _ = 10 * Real.log 2 + Real.log (1000 / 1024) := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  generalize Real.log (1000 / 1024) = L at h3 u' l'
  generalize Real.log 2 = a at h3 h2a h2b
  constructor <;> linarith

theorem molar_example :
    (0.230 : ℝ) < Real.log 10 * (1e4 * 1e-5) ∧ Real.log 10 * (1e4 * 1e-5) < 0.231 := by
  obtain ⟨a, b⟩ := ln10_bounds
  constructor <;> nlinarith

end

end WikiPhysics.AbsorptionCoefficientOptics
