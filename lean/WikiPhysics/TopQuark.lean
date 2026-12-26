import WikiPhysics.Basic

/-!
# Top quark (קווארק טופ)

* **Measured value (axiom).** The total width of the top quark, PDG average
  `Γ_t = 1.42 (+0.19, −0.15) GeV`, i.e. the axiom `1.27 ≤ Γ_t ≤ 1.61` (published bar, recalled
  from memory).
* **Theory vs experiment.** The leading-order width
  `Γ(t → W b) = G_F m_t³/(8π√2) · (1 − x)² (1 + 2x)`, `x = M_W²/m_t²`, `|V_tb| = 1`:
  - `width_LO_bounds`: `Γ_LO ∈ (1.48, 1.49)` GeV;
  - `width_LO_within_error_bar` and `width_NLO_within_error_bar`: both the LO value and the
    value with the QCD correction factor `0.915` (about −8.5 %, quoted from the literature)
    lie inside the measured bar.
  Inputs `G_F = 1.1663788 × 10⁻⁵ GeV⁻²`, `m_t = 172.69 GeV`, `M_W = 80.377 GeV` are used as
  definitions (central values): their uncertainties move `Γ_LO` by less than 1 %, small
  against the 12 % bar.
* **Numbers.** `8π√2 ∈ (35.54, 35.545)`; `ħ = h/(2π e) ∈ (6.5821, 6.5822) × 10⁻¹⁶ eV s`;
  lifetime `ħ/Γ_LO ∈ (4.41, 4.45) × 10⁻²⁵ s`; hadronization time `ħ/(0.2 GeV) ∈ (3.29, 3.30) ×
  10⁻²⁴ s`; Higgs vacuum value `v² = 1/(√2 G_F)` with `246.21 < v < 246.23`; Yukawa coupling
  `√2 · 172.69/246.22 ∈ (0.991, 0.993)`; `t t̄` channels `0.674² + 2 · 0.674 · 0.326 + 0.326² = 1`;
  pairs at the LHC `832 pb × 140 fb⁻¹ = 1.1648 × 10⁸`.
* **Not checked.** The QCD correction itself, the cross-section predictions, the mass
  measurements, vacuum stability, and the history.
-/

namespace WikiPhysics.TopQuark
open WikiPhysics Real

noncomputable section

def GF : ℝ := 1.1663788e-5
def mt : ℝ := 172.69
def MW : ℝ := 80.377
def xW : ℝ := MW ^ 2 / mt ^ 2
/-- `G_F m_t³ (1 − x)² (1 + 2x)`, GeV². -/
def Anum : ℝ := GF * mt ^ 3 * (1 - xW) ^ 2 * (1 + 2 * xW)

lemma sqrt2_bounds : (1.41421 : ℝ) < sqrt 2 ∧ sqrt 2 < 1.41422 := by
  have s2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have s0 : 0 ≤ sqrt 2 := sqrt_nonneg 2
  constructor <;> nlinarith

lemma denom_bounds : (35.54 : ℝ) < 8 * π * sqrt 2 ∧ 8 * π * sqrt 2 < 35.545 := by
  obtain ⟨a, b⟩ := sqrt2_bounds
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have s0 : 0 ≤ sqrt 2 := sqrt_nonneg 2
  constructor
  · nlinarith [mul_lt_mul'' h1 a (by norm_num) (by norm_num)]
  · nlinarith [mul_lt_mul'' h2 b (by linarith) s0]

lemma Anum_bounds : (52.83 : ℝ) < Anum ∧ Anum < 52.84 := by
  unfold Anum xW GF mt MW; constructor <;> norm_num

def gammaLO : ℝ := Anum / (8 * π * sqrt 2)

theorem width_LO_bounds : (1.48 : ℝ) < gammaLO ∧ gammaLO < 1.49 := by
  obtain ⟨a1, a2⟩ := Anum_bounds
  obtain ⟨d1, d2⟩ := denom_bounds
  have hd : 0 < 8 * π * sqrt 2 := by linarith
  unfold gammaLO
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- Total width of the top quark, GeV. -/
axiom Gt : ℝ
/-- PDG: `1.42 (+0.19, −0.15)` GeV. -/
axiom Gt_bar : (⟨1.27, 1.61⟩ : Bar).mem Gt

theorem width_LO_within_error_bar : (⟨1.27, 1.61⟩ : Bar).mem gammaLO := by
  obtain ⟨a, b⟩ := width_LO_bounds
  show (1.27 : ℝ) ≤ gammaLO ∧ gammaLO ≤ 1.61
  constructor <;> linarith

theorem width_NLO_within_error_bar : (⟨1.27, 1.61⟩ : Bar).mem (0.915 * gammaLO) := by
  obtain ⟨a, b⟩ := width_LO_bounds
  show (1.27 : ℝ) ≤ 0.915 * gammaLO ∧ 0.915 * gammaLO ≤ 1.61
  constructor <;> linarith

/-! ## Lifetime and hadronization -/

theorem hbar_eVs : (6.5821e-16 : ℝ) < h / (2 * π * e) ∧ h / (2 * π * e) < 6.5822e-16 := by
  have hh : h = 6.62607015e-34 := rfl
  have he : e = 1.602176634e-19 := rfl
  have h1 := pi_gt_d6; have h2 := pi_lt_d6
  rw [hh, he]
  have hp : (0 : ℝ) < 2 * π * 1.602176634e-19 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Lifetime `ħ/Γ_LO` in seconds (`ħ` in GeV s is `10⁻⁹ h/(2π e)`). -/
theorem lifetime :
    (4.41e-25 : ℝ) < h / (2 * π * e) * 1e-9 / gammaLO ∧ h / (2 * π * e) * 1e-9 / gammaLO < 4.45e-25 := by
  obtain ⟨a1, a2⟩ := hbar_eVs
  obtain ⟨g1, g2⟩ := width_LO_bounds
  have hg : 0 < gammaLO := by linarith
  constructor
  · rw [lt_div_iff₀ hg]; nlinarith
  · rw [div_lt_iff₀ hg]; nlinarith

theorem hadronization_time :
    (3.29e-24 : ℝ) < 6.5821e-25 / 0.2 ∧ (6.5822e-25 : ℝ) / 0.2 < 3.30e-24 := by
  constructor <;> norm_num

/-! ## Higgs vacuum value and the Yukawa coupling -/

theorem vev_bounds : (246.21 : ℝ) ^ 2 < 1 / (sqrt 2 * GF) ∧ 1 / (sqrt 2 * GF) < (246.23 : ℝ) ^ 2 := by
  obtain ⟨a, b⟩ := sqrt2_bounds
  have hp : 0 < sqrt 2 * GF := by unfold GF; positivity
  unfold GF at *
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem yukawa : (0.991 : ℝ) < sqrt 2 * 172.69 / 246.22 ∧ sqrt 2 * 172.69 / 246.22 < (0.993 : ℝ) := by
  obtain ⟨a, b⟩ := sqrt2_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-! ## Decay channels and counting -/

theorem channels_sum : (0.674 : ℝ) ^ 2 + 2 * 0.674 * 0.326 + 0.326 ^ 2 = 1 := by norm_num

theorem lhc_pairs : (832 : ℝ) * 140000 = 1.1648e8 := by norm_num

end

end WikiPhysics.TopQuark
