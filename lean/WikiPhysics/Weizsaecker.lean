import WikiPhysics.Basic

/-!
# Carl Friedrich von Weizsäcker — the pp neutrino flux of the Sun

* Experimental axiom: Borexino, Nature 562, 505 (2018): Φ(pp) = (6.1 ± 0.5 ⁺⁰·³₋₀.₅) × 10¹⁰ cm⁻² s⁻¹;
  errors combined in quadrature: [5.39, 6.68] × 10¹⁰.
* Theory: luminosity constraint, 4p → ⁴He + 2e⁺ + 2ν with ≈ 26.1 MeV of heat per helium nucleus and
  ≈ 92 % of the neutrinos from p + p: Φ(pp) ≈ 0.92 · 2L☉/(4πd² · 26.1 MeV) ≈ 6.0 × 10¹⁰ — inside.
* Excluded: a Sun powered by the CNO cycle alone (no pp neutrinos) and one neutrino per helium nucleus.
* Worked numbers: the semi-empirical mass formula for ⁵⁶Fe, the stability line, the Q value 26.73 MeV.
-/

namespace WikiPhysics.Weizsaecker

/-- In units of 10¹⁰ cm⁻² s⁻¹. -/
axiom phi_pp : ℝ
axiom phi_pp_measured : (⟨6.1 - 0.71, 6.1 + 0.58⟩ : Bar).mem phi_pp

theorem combined_errors : (0.70 : ℝ) ^ 2 < 0.5 ^ 2 + 0.5 ^ 2 ∧ (0.5 : ℝ) ^ 2 + 0.5 ^ 2 < 0.71 ^ 2 ∧
    (0.58 : ℝ) ^ 2 < 0.5 ^ 2 + 0.3 ^ 2 ∧ (0.5 : ℝ) ^ 2 + 0.3 ^ 2 < 0.59 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 0.92 · 2L/(4πd² · 26.1 MeV) in 10¹⁰ cm⁻² s⁻¹, with π ∈ (3.14, 3.15). -/
theorem luminosity_within_error_bar :
    (⟨6.1 - 0.71, 6.1 + 0.58⟩ : Bar).mem
      (0.92 * (2 * 3.828e26 / (4 * Real.pi * 1.495978707e11 ^ 2 * 26.1 * 1.602176634e-13)) / 1e14) := by
  have p1 := Real.pi_gt_d2; have p2 := Real.pi_lt_d2
  have hp : 0 < 4 * Real.pi * 1.495978707e11 ^ 2 * 26.1 * 1.602176634e-13 := by positivity
  constructor
  · change (6.1:ℝ) - 0.71 ≤ _
    rw [show 0.92 * (2 * 3.828e26 / (4 * Real.pi * 1.495978707e11 ^ 2 * 26.1 * 1.602176634e-13)) / 1e14
        = 0.92 * 2 * 3.828e26 / 1e14 / (4 * Real.pi * 1.495978707e11 ^ 2 * 26.1 * 1.602176634e-13) by ring]
    rw [le_div_iff₀ hp]; nlinarith
  · change _ ≤ (6.1:ℝ) + 0.58
    rw [show 0.92 * (2 * 3.828e26 / (4 * Real.pi * 1.495978707e11 ^ 2 * 26.1 * 1.602176634e-13)) / 1e14
        = 0.92 * 2 * 3.828e26 / 1e14 / (4 * Real.pi * 1.495978707e11 ^ 2 * 26.1 * 1.602176634e-13) by ring]
    rw [div_le_iff₀ hp]; nlinarith

theorem cno_only_excluded : ¬ (⟨6.1 - 0.71, 6.1 + 0.58⟩ : Bar).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem one_neutrino_excluded : ¬ (⟨6.1 - 0.71, 6.1 + 0.58⟩ : Bar).mem 3.0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Weizsäcker formula for ⁵⁶Fe with 56^{2/3} ∈ (14.637, 14.638), 56^{1/3} ∈ (3.8258, 3.8259): B ∈ (495.3, 495.5) MeV. -/
theorem iron56 (s t : ℝ) (hs1 : 14.637 < s) (hs2 : s < 14.638) (ht1 : 3.8258 < t) (ht2 : t < 3.8259)
    (q : ℝ) (hq1 : 1.4939 < q) (hq2 : q < 1.4940) :
    495.3 < 15.75 * 56 - 17.8 * s - 0.711 * 26 * 25 / t - 23.7 * 16 / 56 + q ∧
    15.75 * 56 - 17.8 * s - 0.711 * 26 * 25 / t - 23.7 * 16 / 56 + q < (495.5 : ℝ) := by
  have htp : 0 < t := by linarith
  have c1 : 0.711 * 26 * 25 / t < 0.711 * 26 * 25 / 3.8258 := by
    apply div_lt_div_of_pos_left (by norm_num) (by norm_num) ht1
  have c2 : 0.711 * 26 * 25 / 3.8259 < 0.711 * 26 * 25 / t := by
    apply div_lt_div_of_pos_left (by norm_num) htp ht2
  have n1 : (0.711 : ℝ) * 26 * 25 / 3.8258 < 120.80 := by norm_num
  have n2 : (120.79 : ℝ) < 0.711 * 26 * 25 / 3.8259 := by norm_num
  constructor <;> nlinarith

theorem powers : (14.637 : ℝ) ^ 3 < 56 ^ 2 ∧ (56 : ℝ) ^ 2 < 14.638 ^ 3 ∧ (3.8258 : ℝ) ^ 3 < 56 ∧ (56 : ℝ) < 3.8259 ^ 3 ∧
    (1.4939 : ℝ) ^ 2 * 56 < 11.18 ^ 2 ∧ (11.18 : ℝ) ^ 2 < 1.4940 ^ 2 * 56 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Stability line at A = 56: Z = 28/(1 + (0.711/94.8)·56^{2/3}) ≈ 25.2. -/
theorem stability (s : ℝ) (hs1 : 14.637 < s) (hs2 : s < 14.638) :
    25.2 < 28 / (1 + 0.711 / (4 * 23.7) * s) ∧ 28 / (1 + 0.711 / (4 * 23.7) * s) < (25.3 : ℝ) := by
  have hp : 0 < 1 + 0.711 / (4 * 23.7) * s := by nlinarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.Weizsaecker
