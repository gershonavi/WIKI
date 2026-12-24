import WikiPhysics.Basic

/-!
# Atmospheric methane — growth since 1750 and a one-box budget

* Experimental axioms (IPCC AR5 / NOAA, as quoted in the source article):
  pre-industrial (1750) mole fraction 722 ± 25 ppb; 2011 global mean 1803.1 ± 0.6 ppb;
  2022 global mean 1911.8 ± 0.6 ppb.
* Propagated: the 2011/1750 ratio lies in [2.41, 2.59], i.e. an increase of 141–159 %,
  consistent with the IPCC wording "about 150 %". Propagation only.
* One-box budget (conversion 1 ppb ≈ 2.78 Tg CH₄ and lifetime τ = 9.1 yr taken as given):
  the 2022 burden is in [5313, 5317] Tg and the chemical sink B/τ in [583, 585] Tg per year.
* Exclusion: a factor of 2.0 ("doubling") is outside the propagated range for 2011.
-/

namespace WikiPhysics.AtmosphericMethane

def ch4_1750 : Bar := ⟨722 - 25, 722 + 25⟩
def ch4_2011 : Bar := ⟨1803.1 - 0.6, 1803.1 + 0.6⟩
def ch4_2022 : Bar := ⟨1911.8 - 0.6, 1911.8 + 0.6⟩

axiom c1750 : ℝ
axiom c1750_measured : ch4_1750.mem c1750
axiom c2011 : ℝ
axiom c2011_measured : ch4_2011.mem c2011
axiom c2022 : ℝ
axiom c2022_measured : ch4_2022.mem c2022

theorem ratio_within (a b : ℝ) (ha : ch4_1750.mem a) (hb : ch4_2011.mem b) :
    (2.41 : ℝ) ≤ b / a ∧ b / a ≤ 2.59 := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have a1' : (722 - 25 : ℝ) ≤ a := a1
  have a2' : a ≤ (722 + 25 : ℝ) := a2
  have b1' : (1803.1 - 0.6 : ℝ) ≤ b := b1
  have b2' : b ≤ (1803.1 + 0.6 : ℝ) := b2
  have hpos : (0 : ℝ) < a := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem about_150_percent_within : (2.41 : ℝ) ≤ 2.5 ∧ (2.5 : ℝ) ≤ 2.59 := by norm_num

theorem doubling_excluded (a b : ℝ) (ha : ch4_1750.mem a) (hb : ch4_2011.mem b) : b / a ≠ 2 := by
  intro h; have := (ratio_within a b ha hb).1; rw [h] at this; norm_num at this

theorem burden_and_sink (c : ℝ) (hc : ch4_2022.mem c) :
    (5313 : ℝ) ≤ c * 2.78 ∧ c * 2.78 ≤ 5317 ∧ (583 : ℝ) ≤ c * 2.78 / 9.1 ∧ c * 2.78 / 9.1 ≤ 585 := by
  obtain ⟨h1, h2⟩ := hc
  have h1' : (1911.8 - 0.6 : ℝ) ≤ c := h1
  have h2' : c ≤ (1911.8 + 0.6 : ℝ) := h2
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

end WikiPhysics.AtmosphericMethane
