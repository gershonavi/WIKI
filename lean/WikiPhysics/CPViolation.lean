import WikiPhysics.Basic

/-!
# CP violation (הפרת CP)

* **Measured values (axioms; values recalled from the Particle Data Group tables, bars are ours
  in the sense that they are quoted from memory).** In the units used below
  (10⁻³ for `|η₊₋|` and for branching ratios of `K_L`, 10⁻¹⁰ s for lifetimes):
  `|η₊₋| = 2.232 ± 0.011`, `B(K_S → π⁺π⁻) = 0.6920 ± 0.0005`, `τ_S = 0.8954 ± 0.0004`,
  `τ_L = 511.6 ± 2.1`, `B(K_L → π⁺π⁻) = 1.967 ± 0.010`.
* **Theory vs experiment.** By definition `η₊₋ = A(K_L→π⁺π⁻)/A(K_S→π⁺π⁻)`, so
  `B(K_L→π⁺π⁻) = |η₊₋|² · B(K_S→π⁺π⁻) · τ_L/τ_S`. `kl_pipi_within_error_bar` proves that this
  prediction, evaluated with the measured inputs, differs from the measured `K_L` branching
  ratio by less than 0.045 × 10⁻³ (the propagated input uncertainty is about ±0.03).
* **Exact algebra.**
  - `physical_phases`: an `n × n` unitary matrix has `n²` real parameters, `n(n−1)/2` of them
    angles; removing `2n − 1` relative quark phases leaves `(n−1)(n−2)/2` phases: 0 for two
    generations, 1 for three, 3 for four;
  - `semileptonic_asymmetry`: with `ε = x + iy`,
    `(|1+ε|² − |1−ε|²)/(|1+ε|² + |1−ε|²) = 2x/(1 + x² + y²)`;
  - `direct_cp_identity`: `cos(δ+φ) − cos(δ−φ) = −2 sin δ sin φ` (two amplitudes need both a
    weak and a strong phase difference);
  - `sin_two_beta`: for the triangle apex (0.16, 0.35), `tan β = 0.35/0.84 = 5/12` and
    `sin 2β = sin(2 arctan(5/12)) = 120/169`.
* **Numbers.** Direct-CP example `0.1√3/(2.02 + 0.1√3) ∈ (0.0789, 0.0790)`; superweak phase
  `tan φ_SW = 2Δm/(Γ_S − Γ_L) ∈ (0.949, 0.950)` with `Δm = 0.5293 × 10¹⁰ s⁻¹`; double ratio
  `1 − 6 · 0.00166 = 0.99004`; Wolfenstein estimate `A²λ⁶η̄ = 0.826² · 0.225⁶ · 0.357
  ∈ (3.15, 3.17) × 10⁻⁵`; θ bound `1.8 × 10⁻²⁶ / 10⁻¹⁶ = 1.8 × 10⁻¹⁰`.
* **Not checked.** The crossing time 12.2 τ_S (it needs a logarithm), the B-meson value 0.48,
  the CKM fits, the statistical significances, and the neutrino results.
-/

namespace WikiPhysics.CPViolation
open WikiPhysics Real

noncomputable section

/-! ## Counting phases -/

theorem physical_phases (n : ℝ) :
    n ^ 2 - n * (n - 1) / 2 - (2 * n - 1) = (n - 1) * (n - 2) / 2 := by ring

theorem phases_2_3_4 :
    ((2:ℝ) - 1) * (2 - 2) / 2 = 0 ∧ ((3:ℝ) - 1) * (3 - 2) / 2 = 1 ∧ ((4:ℝ) - 1) * (4 - 2) / 2 = 3 := by
  norm_num

/-! ## Kaon algebra -/

theorem semileptonic_asymmetry (x y : ℝ) :
    (((1 + x) ^ 2 + y ^ 2) - ((1 - x) ^ 2 + y ^ 2)) / (((1 + x) ^ 2 + y ^ 2) + ((1 - x) ^ 2 + y ^ 2))
      = 2 * x / (1 + x ^ 2 + y ^ 2) := by
  have h1 : (0:ℝ) < 1 + x ^ 2 + y ^ 2 := by positivity
  have h2 : ((1 + x) ^ 2 + y ^ 2) + ((1 - x) ^ 2 + y ^ 2) = 2 * (1 + x ^ 2 + y ^ 2) := by ring
  have h3 : ((1 + x) ^ 2 + y ^ 2) - ((1 - x) ^ 2 + y ^ 2) = 2 * (2 * x) := by ring
  rw [h2, h3, mul_div_mul_left _ _ (two_ne_zero)]

theorem superweak_tan :
    (0.949 : ℝ) < 2 * 0.5293 / (1 / 0.8954 - 1 / 511.6) ∧
    2 * 0.5293 / (1 / 0.8954 - 1 / 511.6) < (0.950 : ℝ) := by
  constructor <;> norm_num

theorem double_ratio : (1 : ℝ) - 6 * 0.00166 = 0.99004 := by norm_num

/-! ## Direct CP violation -/

theorem direct_cp_identity (δ φ : ℝ) : cos (δ + φ) - cos (δ - φ) = -2 * sin δ * sin φ := by
  rw [cos_add, cos_sub]; ring

theorem direct_cp_example :
    (0.0789 : ℝ) < 0.1 * sqrt 3 / (2.02 + 0.1 * sqrt 3) ∧
    0.1 * sqrt 3 / (2.02 + 0.1 * sqrt 3) < (0.0790 : ℝ) := by
  have h3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs : 0 ≤ sqrt 3 := sqrt_nonneg 3
  have lo : (1.732 : ℝ) < sqrt 3 := by nlinarith
  have hi : sqrt 3 < (1.7321 : ℝ) := by nlinarith
  have hp : (0:ℝ) < 2.02 + 0.1 * sqrt 3 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-! ## The unitarity triangle -/

theorem apex_tan : (0.35 : ℝ) / (1 - 0.16) = 5 / 12 := by norm_num

theorem sin_two_beta : sin (2 * arctan (5 / 12 : ℝ)) = 120 / 169 := by
  rw [sin_two_mul, sin_arctan, cos_arctan]
  have : sqrt (1 + (5 / 12 : ℝ) ^ 2) = 13 / 12 := by
    rw [show (1:ℝ) + (5 / 12) ^ 2 = (13 / 12) ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  rw [this]; norm_num

theorem jarlskog_wolfenstein :
    (3.15e-5 : ℝ) < 0.826 ^ 2 * 0.225 ^ 6 * 0.357 ∧ 0.826 ^ 2 * 0.225 ^ 6 * 0.357 < (3.17e-5 : ℝ) := by
  constructor <;> norm_num

theorem theta_bound : (1.8e-26 : ℝ) / 1e-16 = 1.8e-10 := by norm_num

/-! ## Measured kaon quantities (values from memory) -/

/-- `|η₊₋|`, units of 10⁻³. -/
axiom eta : ℝ
axiom eta_bar : (pm 2.232 0.011).mem eta
/-- `B(K_S → π⁺π⁻)`. -/
axiom bS : ℝ
axiom bS_bar : (pm 0.6920 0.0005).mem bS
/-- `τ_S`, units of 10⁻¹⁰ s. -/
axiom tauS : ℝ
axiom tauS_bar : (pm 0.8954 0.0004).mem tauS
/-- `τ_L`, units of 10⁻¹⁰ s. -/
axiom tauL : ℝ
axiom tauL_bar : (pm 511.6 2.1).mem tauL
/-- `B(K_L → π⁺π⁻)`, units of 10⁻³. -/
axiom bL : ℝ
axiom bL_bar : (pm 1.967 0.010).mem bL

/-- Prediction `|η₊₋|² B_S τ_L/τ_S`, in units of 10⁻³ (the factor 10⁻⁶ of `η²` times 10³). -/
def bL_pred : ℝ := eta ^ 2 * bS * (tauL / tauS) / 1000

theorem kl_pipi_within_error_bar : |bL_pred - bL| < 0.045 := by
  obtain ⟨e1, e2⟩ := eta_bar
  obtain ⟨b1, b2⟩ := bS_bar
  obtain ⟨s1, s2⟩ := tauS_bar
  obtain ⟨l1, l2⟩ := tauL_bar
  obtain ⟨m1, m2⟩ := bL_bar
  simp only [pm] at e1 e2 b1 b2 s1 s2 l1 l2 m1 m2
  have hs : 0 < tauS := by linarith
  have r1 : (568.7 : ℝ) ≤ tauL / tauS := by rw [le_div_iff₀ hs]; linarith
  have r2 : tauL / tauS ≤ (574 : ℝ) := by rw [div_le_iff₀ hs]; linarith
  have q1 : (4.932 : ℝ) ≤ eta ^ 2 := by nlinarith
  have q2 : eta ^ 2 ≤ (5.032 : ℝ) := by nlinarith
  have p1 : (3.4104 : ℝ) ≤ eta ^ 2 * bS := by
    nlinarith [mul_le_mul q1 b1 (by norm_num) (by positivity)]
  have p2 : eta ^ 2 * bS ≤ (3.4847 : ℝ) := by
    nlinarith [mul_le_mul q2 b2 (by linarith) (by norm_num)]
  have t1 : (3.4104 : ℝ) * 568.7 ≤ eta ^ 2 * bS * (tauL / tauS) :=
    mul_le_mul p1 r1 (by norm_num) (by linarith)
  have t2 : eta ^ 2 * bS * (tauL / tauS) ≤ (3.4847 : ℝ) * 574 :=
    mul_le_mul p2 r2 (by positivity) (by norm_num)
  unfold bL_pred
  rw [abs_sub_lt_iff]
  constructor <;> linarith

end

end WikiPhysics.CPViolation
