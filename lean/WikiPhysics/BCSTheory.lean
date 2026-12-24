import WikiPhysics.Basic

/-!
# BCS theory — isotope effect and the gap ratio

Theory (weak coupling): T_c = 1.134 (ħω_D/k_B) e^{−1/N(0)V} with ω_D ∝ M^{−1/2}, so the isotope
exponent is α = −d ln T_c / d ln M = 1/2; and 2Δ(0)/k_BT_c = 2 × 1.764 = 3.528 (the number 1.764
comes from solving the gap equation numerically, done in the article, not in Lean).

* Experimental axiom 1: isotope exponent of mercury, α = 0.50 with *our* bar ± 0.03 (the 1950–51
  measurements of Maxwell and of Reynolds, Serin, Wright and Nesbitt give values close to 0.5).
* `isotope_within`: α = 1/2 is in the bar; `no_phonon_excluded`: α = 0 is not.
* `mercury_shift`: √(202/198) − 1 is between 0.0100 and 0.0101, so replacing ²⁰²Hg by ¹⁹⁸Hg raises
  T_c ≈ 4.15 K by about 0.042 K.
* Experimental axiom 2: lead, 2Δ(0)/k_BT_c = 4.36 with *our* bar ± 0.10 (tunnelling gap ≈ 1.35 meV,
  T_c = 7.19 K).
* `lead_strong_coupling`: the weak-coupling BCS ratio 3.528 is excluded for lead — lead is a
  strong-coupling superconductor, where the plain BCS formula is not expected to hold.
* `aluminium_coupling`: for Al (T_c = 1.175 K, Θ_D = 428 K) the formula needs
  e^{−1/N(0)V} = 1.175/(1.134 × 428), between 0.00242 and 0.00243.
-/

namespace WikiPhysics.BCSTheory

def barAlpha : Bar := ⟨0.50 - 0.03, 0.50 + 0.03⟩
axiom alphaHg : ℝ
axiom alphaHg_measured : barAlpha.mem alphaHg

theorem isotope_within : barAlpha.mem (1 / 2) := by
  constructor <;> norm_num [barAlpha]

theorem no_phonon_excluded : ¬ barAlpha.mem 0 := by
  rintro ⟨h, -⟩; norm_num [barAlpha] at h

theorem mercury_shift : (0.0100 : ℝ) < Real.sqrt (202 / 198) - 1 ∧ Real.sqrt (202 / 198) - 1 < 0.0101 := by
  constructor
  · have : (1.0100 : ℝ) < Real.sqrt (202 / 198) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · have : Real.sqrt (202 / 198) < (1.0101 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

def barPb : Bar := ⟨4.36 - 0.10, 4.36 + 0.10⟩
axiom ratioPb : ℝ
axiom ratioPb_measured : barPb.mem ratioPb

theorem lead_strong_coupling : ¬ barPb.mem (2 * 1.764) := by
  rintro ⟨h, -⟩; norm_num [barPb] at h

theorem aluminium_coupling : (0.00242 : ℝ) < 1.175 / (1.134 * 428) ∧ (1.175 : ℝ) / (1.134 * 428) < 0.00243 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.BCSTheory
