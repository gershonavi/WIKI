import Mathlib

/-!
# Strained silicon — סיליקון מתוח

* `lattice`, `in_plane`, `out_of_plane`: for x = 0.2 the alloy constant is 5.47 Å, the in-plane strain 0.75 % to
  0.76 %, the perpendicular strain -0.59 % to -0.58 %; `free_surface`: the latter makes the normal stress vanish.
* `splitting`: 0.122 to 0.124 eV, i.e. between 4.7 and 4.8 times kT; `lower_valleys`: if e^{-u} ≤ 0.01 the two
  lower valleys hold more than 98 % of the electrons.
* `conductivity_mass`: the average of the inverse masses equals (m_t + 2 m_l)/(3 m_l m_t).
* `mass_gain`: the measured masses give a gain of 1.355 to 1.362.
* `mass_alone_excluded`: the measured mobility gain is larger; `scattering_factor`: the missing factor.
* `uniaxial`: 1 GPa along ⟨110⟩ is a strain of 0.59 % to 0.60 %.

Experimental axioms (from memory).
* Cyclotron masses m_l = 0.9163 ± 0.0004 and m_t = 0.1905 ± 0.0001 (published).
* Mobility gain 1.7 (the encyclopedic "70 %"); the bar ± 0.1 is ours.
Inputs: the lattice formula, C₁₁ = 166, C₁₂ = 64 GPa, Ξ_u = 9.16 eV, kT = 0.02585 eV.
Not proved: the critical-thickness formula and the deformation-potential model.
-/

namespace WikiPhysics.StrainedSilicon

noncomputable section

def aAlloy (x : ℝ) : ℝ := 5.431 + 0.200 * x + 0.027 * x ^ 2

theorem lattice : (5.472 : ℝ) < aAlloy 0.2 ∧ aAlloy 0.2 < (5.473 : ℝ) := by
  unfold aAlloy; constructor <;> norm_num

def ePar : ℝ := (aAlloy 0.2 - 5.431) / 5.431
def ePerp : ℝ := -(2 * 64 / 166) * ePar

theorem in_plane : (0.0075 : ℝ) < ePar ∧ ePar < (0.0076 : ℝ) := by
  unfold ePar aAlloy; constructor <;> norm_num

theorem free_surface : 2 * 64 * ePar + 166 * ePerp = 0 := by unfold ePerp; ring

theorem out_of_plane : (-0.0059 : ℝ) < ePerp ∧ ePerp < (-0.0058 : ℝ) := by
  unfold ePerp ePar aAlloy; constructor <;> norm_num

theorem splitting : (0.122 : ℝ) < 9.16 * (ePar - ePerp) ∧ 9.16 * (ePar - ePerp) < (0.124 : ℝ) ∧
    (4.7 : ℝ) < 9.16 * (ePar - ePerp) / 0.02585 ∧ 9.16 * (ePar - ePerp) / 0.02585 < (4.8 : ℝ) := by
  unfold ePerp ePar aAlloy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- share of the two lower valleys, w = e^{-ΔE/kT} -/
theorem lower_valleys (w : ℝ) (h0 : 0 < w) (h : w ≤ 0.01) : (0.98 : ℝ) < 2 / (2 + 4 * w) := by
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem unstrained_share : (2 : ℝ) / (2 + 4 * 1) = 1 / 3 := by norm_num

theorem conductivity_mass (l t : ℝ) (hl : 0 < l) (ht : 0 < t) :
    3 / (1 / l + 2 / t) = 3 * l * t / (t + 2 * l) := by
  have h1 : l ≠ 0 := hl.ne'
  have h2 : t ≠ 0 := ht.ne'
  have h3 : t + 2 * l ≠ 0 := by positivity
  have e : 1 / l + 2 / t = (t + 2 * l) / (l * t) := by
    rw [div_add_div _ _ h1 h2]; congr 1; ring
  rw [e, div_div_eq_mul_div]
  congr 1; ring

axiom ml : ℝ
axiom mt : ℝ
/-- longitudinal mass; published bar -/
axiom ml_bar : |ml - 0.9163| ≤ 0.0004
/-- transverse mass; published bar -/
axiom mt_bar : |mt - 0.1905| ≤ 0.0001

/-- ratio of the average conductivity mass to the transverse mass: 3 m_l/(m_t + 2 m_l) -/
def gain : ℝ := 3 * ml / (mt + 2 * ml)

theorem mass_gain : (1.355 : ℝ) < gain ∧ gain < (1.362 : ℝ) := by
  have a := abs_le.mp ml_bar
  have b := abs_le.mp mt_bar
  have p : 0 < mt + 2 * ml := by linarith [a.1, b.1]
  unfold gain
  constructor
  · rw [lt_div_iff₀ p]; linarith [a.1, a.2, b.1, b.2]
  · rw [div_lt_iff₀ p]; linarith [a.1, a.2, b.1, b.2]

axiom mu : ℝ
/-- measured ratio of electron mobilities, strained to unstrained; our bar -/
axiom mu_bar : |mu - 1.7| ≤ 0.1

theorem mass_alone_excluded : gain < mu := by
  have b := abs_le.mp mu_bar
  linarith [mass_gain.2, b.1]

theorem scattering_factor : (1.17 : ℝ) < mu / gain ∧ mu / gain < (1.33 : ℝ) := by
  have b := abs_le.mp mu_bar
  obtain ⟨l, u⟩ := mass_gain
  have p : 0 < gain := by linarith
  constructor
  · rw [lt_div_iff₀ p]; linarith [b.1]
  · rw [div_lt_iff₀ p]; linarith [b.2]

theorem uniaxial : (0.0059 : ℝ) < 1 / 169 ∧ (1 : ℝ) / 169 < 0.0060 := by constructor <;> norm_num

end

end WikiPhysics.StrainedSilicon
