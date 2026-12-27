import WikiPhysics.Basic

/-!
# Cross section (חתך פעולה (פיזיקה))

* **Measured values (axioms).** Z-boson parameters from the LEP line-shape fit as tabulated by
  the Particle Data Group (recalled from memory): `M_Z = 91.1876 ± 0.0021 GeV`,
  `Γ_Z = 2495.2 ± 2.3 MeV`, `Γ_ee = 83.91 ± 0.12 MeV`, `Γ_had = 1744.4 ± 2.0 MeV`; the hadronic
  pole cross section `σ⁰_had = 41.48 ± 0.07 nb`. The last bar is **ours**: it covers both the
  LEP 2006 value (41.540 ± 0.037 nb) and the 2019 luminosity re-analysis (41.481 ± 0.033 nb).
* **Theory vs experiment.** `z_peak_within_error_bar`: the Breit–Wigner peak formula
  `σ⁰ = 12π (ħc)² Γ_ee Γ_had / (M_Z² Γ_Z²)`, with `(ħc)² = 0.3893794 GeV² mb`, lies within
  0.3 nb of the measured value (the input bars propagate to about ±0.19 nb). Caveat: LEP
  extracted the widths from the same line-shape fit, so this is a consistency check of the
  formula, not an independent measurement.
* **Exact algebra and calculus.**
  - `hard_sphere_area`: `∫₀^R 2π b db = π R²`;
  - `attenuation_ode`: `I(x) = I₀ e^{−μx}` satisfies `I' = −μ I` (Beer–Lambert);
  - `rutherford_from_impact`: with `b = A cot(θ/2)`, `|db/dθ| = A/(2 sin²(θ/2))` and
    `sin θ = 2 sin(θ/2) cos(θ/2)`, `(b/sin θ) |db/dθ| = A²/(4 sin⁴(θ/2))`.
* **Numbers.** Rutherford at 90°: `(227.5/20)²/(sin(π/4))⁴ = 517.5625 fm²`; lead nucleus
  radius `1.2 · 208^{1/3} ∈ (7.10, 7.12)` fm; nitrogen mean free path
  `1/(√2 · 2.45 × 10²⁵ · π (3.7 × 10⁻¹⁰)²) ∈ (6.70, 6.72) × 10⁻⁸ m`; lead attenuation
  `0.0710 · 11.35 = 0.80585 cm⁻¹`, `σ = 0.80585/3.30 × 10²² ∈ (24.4, 24.5)` b, half-value
  layer `ln 2/0.80585 ∈ (0.860, 0.861)` cm; Thomson `8π r_e²/3 ∈ (0.6652, 0.6653)` b with
  `r_e = 2.8179403 fm`; fog visibility `3.912/(10⁸ · 2π · 10⁻¹⁰) ∈ (62.2, 62.3)` m; Higgs count
  `55 pb × 140 fb⁻¹ = 7.7 × 10⁶`.
* **Not checked.** The partial-wave formulas, the optical theorem, the lead attenuation
  coefficient itself (NIST value from memory), and the Mie extinction efficiency 2.
-/

namespace WikiPhysics.CrossSection
open WikiPhysics Real

noncomputable section

/-! ## Classical geometry -/

theorem hard_sphere_area (R : ℝ) : ∫ b in (0 : ℝ)..R, 2 * π * b = π * R ^ 2 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun x => π * x ^ 2) (2 * π * x) x := by
    intro x _
    have := (hasDerivAt_pow 2 x).const_mul π
    convert this using 1
    first | ring | (simp; ring) | (norm_num; ring) | norm_num | simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  ring

theorem attenuation_ode (I0 μ x : ℝ) :
    HasDerivAt (fun x => I0 * exp (-μ * x)) (-μ * (I0 * exp (-μ * x))) x := by
  have h1 : HasDerivAt (fun x => -μ * x) (-μ) x := by
    simpa using (hasDerivAt_id x).const_mul (-μ)
  have h2 := (h1.exp).const_mul I0
  convert h2 using 1; ring

theorem rutherford_from_impact (A s co : ℝ) (hs : s ≠ 0) (hc : co ≠ 0) :
    (A * co / s) / (2 * s * co) * (A / (2 * s ^ 2)) = A ^ 2 / (4 * s ^ 4) := by
  first | (field_simp; ring) | field_simp

/-! ## Numbers -/

theorem rutherford_90 : (227.5 / 20 : ℝ) ^ 2 / (sin (π / 4)) ^ 4 = 517.5625 := by
  rw [sin_pi_div_four]
  have h2 : (sqrt 2 / 2) ^ 4 = (1 / 4 : ℝ) := by
    have : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have e : (sqrt 2 / 2) ^ 4 = (sqrt 2 ^ 2) ^ 2 / 16 := by ring
    rw [e, this]; norm_num
  rw [h2]; norm_num

theorem lead_radius : (7.10 : ℝ) ^ 3 < 1.2 ^ 3 * 208 ∧ (1.2 : ℝ) ^ 3 * 208 < 7.12 ^ 3 := by
  constructor <;> norm_num

theorem nitrogen_mfp :
    (6.70e-8 : ℝ) < 1 / (sqrt 2 * 2.45e25 * π * (3.7e-10) ^ 2) ∧
    1 / (sqrt 2 * 2.45e25 * π * (3.7e-10) ^ 2) < 6.72e-8 := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have s2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have s0 : 0 ≤ sqrt 2 := sqrt_nonneg 2
  have sl : (1.41421 : ℝ) < sqrt 2 := by nlinarith
  have su : sqrt 2 < (1.41422 : ℝ) := by nlinarith
  have hp : 0 < sqrt 2 * 2.45e25 * π * (3.7e-10 : ℝ) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith [mul_lt_mul'' su h2 s0 (by linarith)]
  · rw [div_lt_iff₀ hp]; nlinarith [mul_lt_mul'' sl h1 (by norm_num) (by norm_num)]

theorem lead_mu : (0.0710 : ℝ) * 11.35 = 0.80585 := by norm_num

theorem lead_sigma :
    (24.4e-24 : ℝ) < 0.80585 / 3.30e22 ∧ (0.80585 : ℝ) / 3.30e22 < 24.5e-24 := by
  constructor <;> norm_num

theorem half_value_layer : (0.860 : ℝ) < log 2 / 0.80585 ∧ log 2 / 0.80585 < 0.861 := by
  have h1 := log_two_gt_d9; have h2 := log_two_lt_d9
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem thomson :
    (0.6652 : ℝ) < 8 * π / 3 * (2.8179403e-15) ^ 2 * 1e28 ∧
    8 * π / 3 * (2.8179403e-15 : ℝ) ^ 2 * 1e28 < 0.6653 := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  constructor <;> nlinarith

theorem fog_visibility :
    (62.2 : ℝ) < 3.912 / (1e8 * (2 * π * (1e-5) ^ 2)) ∧ 3.912 / (1e8 * (2 * π * (1e-5) ^ 2)) < (62.3 : ℝ) := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have hp : (0 : ℝ) < 1e8 * (2 * π * (1e-5) ^ 2) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem higgs_count : (55 : ℝ) * (140 * 1000) = 7.7e6 := by norm_num

/-! ## The Z resonance -/

/-- `M_Z`, GeV. -/
axiom MZ : ℝ
axiom MZ_bar : (pm 91.1876 0.0021).mem MZ
/-- `Γ_Z`, MeV. -/
axiom GZ : ℝ
axiom GZ_bar : (pm 2495.2 2.3).mem GZ
/-- `Γ_ee`, MeV. -/
axiom Gee : ℝ
axiom Gee_bar : (pm 83.91 0.12).mem Gee
/-- `Γ_had`, MeV. -/
axiom Ghad : ℝ
axiom Ghad_bar : (pm 1744.4 2.0).mem Ghad
/-- `σ⁰_had`, nb. -/
axiom sigma0 : ℝ
axiom sigma0_bar : (pm 41.48 0.07).mem sigma0

/-- `12π (ħc)² Γ_ee Γ_had/(M_Z² Γ_Z²)` in nb, with `(ħc)² = 389379.4 GeV² nb`. -/
def sigma_pred : ℝ := 12 * π * 389379.4 * (Gee * Ghad / GZ ^ 2) / MZ ^ 2

theorem z_peak_within_error_bar : |sigma_pred - sigma0| < 0.3 := by
  obtain ⟨m1, m2⟩ := MZ_bar
  obtain ⟨g1, g2⟩ := GZ_bar
  obtain ⟨e1, e2⟩ := Gee_bar
  obtain ⟨h1, h2⟩ := Ghad_bar
  obtain ⟨s1, s2⟩ := sigma0_bar
  simp only [pm] at m1 m2 g1 g2 e1 e2 h1 h2 s1 s2
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have e1' : (83.79 : ℝ) ≤ Gee := by linarith
  have e2' : Gee ≤ (84.03 : ℝ) := by linarith
  have h1' : (1742.4 : ℝ) ≤ Ghad := by linarith
  have h2' : Ghad ≤ (1746.4 : ℝ) := by linarith
  have g1' : (2492.9 : ℝ) ≤ GZ := by linarith
  have g2' : GZ ≤ (2497.5 : ℝ) := by linarith
  have m1' : (91.1855 : ℝ) ≤ MZ := by linarith
  have m2' : MZ ≤ (91.1897 : ℝ) := by linarith
  -- numerator Γ_ee Γ_had
  have n1 : (83.79 : ℝ) * 1742.4 ≤ Gee * Ghad := mul_le_mul e1' h1' (by norm_num) (by linarith)
  have n2 : Gee * Ghad ≤ (84.03 : ℝ) * 1746.4 := mul_le_mul e2' h2' (by linarith) (by norm_num)
  have hG : 0 < GZ ^ 2 := by positivity
  have gl : (2492.9 : ℝ) ^ 2 ≤ GZ ^ 2 := by
    rw [sq, sq]; exact mul_self_le_mul_self (by norm_num) g1'
  have gu : GZ ^ 2 ≤ (2497.5 : ℝ) ^ 2 := by
    rw [sq, sq]; exact mul_self_le_mul_self (by linarith) g2'
  have q1 : (0.023406 : ℝ) ≤ Gee * Ghad / GZ ^ 2 := by
    rw [le_div_iff₀ hG]; linarith only [gu, n1]
  have q2 : Gee * Ghad / GZ ^ 2 ≤ (0.023614 : ℝ) := by
    rw [div_le_iff₀ hG]; linarith only [gl, n2]
  have hM : 0 < MZ ^ 2 := by positivity
  have ml : (91.1855 : ℝ) ^ 2 ≤ MZ ^ 2 := by
    rw [sq, sq]; exact mul_self_le_mul_self (by norm_num) m1'
  have mu : MZ ^ 2 ≤ (91.1897 : ℝ) ^ 2 := by
    rw [sq, sq]; exact mul_self_le_mul_self (by linarith) m2'
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Gee * Ghad / GZ ^ 2 := ⟨_, rfl⟩
  rw [← hq] at q1 q2
  have hs : sigma_pred = 12 * π * 389379.4 * q / MZ ^ 2 := by rw [hq]; rfl
  have pq1 : (3.1415 : ℝ) * 0.023406 ≤ π * q := mul_le_mul p1.le q1 (by norm_num) (by linarith only [p1])
  have pq2 : π * q ≤ (3.1416 : ℝ) * 0.023614 :=
    mul_le_mul p2.le q2 (by linarith only [q1]) (by norm_num)
  have A : 41.31 * MZ ^ 2 < 12 * π * 389379.4 * q :=
    calc 41.31 * MZ ^ 2 ≤ 41.31 * (91.1897 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left mu (by norm_num)
      _ < 12 * 389379.4 * ((3.1415 : ℝ) * 0.023406) := by norm_num
      _ ≤ 12 * 389379.4 * (π * q) := mul_le_mul_of_nonneg_left pq1 (by norm_num)
      _ = 12 * π * 389379.4 * q := by ring
  have B : 12 * π * 389379.4 * q < 41.70 * MZ ^ 2 :=
    calc 12 * π * 389379.4 * q = 12 * 389379.4 * (π * q) := by ring
      _ ≤ 12 * 389379.4 * ((3.1416 : ℝ) * 0.023614) := mul_le_mul_of_nonneg_left pq2 (by norm_num)
      _ < 41.70 * (91.1855 : ℝ) ^ 2 := by norm_num
      _ ≤ 41.70 * MZ ^ 2 := mul_le_mul_of_nonneg_left ml (by norm_num)
  have lo : (41.31 : ℝ) < sigma_pred := by rw [hs, lt_div_iff₀ hM]; exact A
  have hi : sigma_pred < (41.70 : ℝ) := by rw [hs, div_lt_iff₀ hM]; exact B
  rw [abs_sub_lt_iff]; constructor
  · linarith only [lo, hi, s1, s2]
  · linarith only [lo, hi, s1, s2]

end

end WikiPhysics.CrossSection
