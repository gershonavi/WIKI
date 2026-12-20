import WikiPhysics.Basic

/-!
# List of nominees for the Nobel Prize in Physics — Rayleigh's nitrogen anomaly (Nobel Prize 1904)

Lord Rayleigh weighed a standard glass globe filled, under fixed conditions, with nitrogen prepared
in two ways (Rayleigh & Ramsay, Phil. Trans. R. Soc. A 186, 187 (1895)):

* "atmospheric nitrogen" (air with O₂, CO₂ and water removed): 2.3103, 2.3100, 2.3102 g
  (hot copper, hot iron, ferrous hydrate);
* "chemical nitrogen" (from nitric oxide, nitrous oxide, ammonium nitrite, urea …):
  2.3001, 2.2990, 2.2987, 2.2985, 2.2987 g.

**Error bars.** The bars below are the spreads of Rayleigh's own determinations, not a modern
statistical analysis: atmospheric 2.3102 ± 0.0002 g, chemical 2.2990 ± 0.0007 g (the half-range of
the five chemical values is 0.0008 g around their mean 2.2993; the bar is centred on Rayleigh's quoted
2.2990 g and covers all but the nitric-oxide value).

* The two bars are disjoint: the two "nitrogens" cannot be the same gas.
* If atmospheric nitrogen is N₂ with a mole fraction x of argon, then
  m_atm / m_chem = 1 + x (M_Ar/M_N₂ − 1), so x = (m_atm/m_chem − 1)/(M_Ar/M_N₂ − 1).
  Every pair of values in the bars gives 1.05 % < x < 1.24 %.
* Within: the modern argon fraction of the N₂ + Ar remainder of dry air,
  0.934/(78.084 + 0.934) = 1.18 %.
* Excluded: pure nitrogen (x = 0), and the argon fraction of whole air, 0.934 % (oxygen was
  removed, so argon is concentrated relative to whole air).
-/

namespace WikiPhysics.ListOfNobelPhysicsNominees

axiom mAtm : ℝ
axiom mChem : ℝ
/-- Rayleigh 1895: globe filled with atmospheric nitrogen (spread of three methods). -/
axiom atm_bar : (pm 2.3102 0.0002).mem mAtm
/-- Rayleigh 1895: globe filled with chemical nitrogen (spread of five sources). -/
axiom chem_bar : (pm 2.2990 0.0007).mem mChem

/-- The two kinds of nitrogen cannot be the same gas: the bars do not overlap. -/
theorem same_gas_excluded : ∀ m : ℝ, ¬ ((pm 2.3102 0.0002).mem m ∧ (pm 2.2990 0.0007).mem m) := by
  rintro m ⟨⟨h1, _⟩, ⟨_, h2⟩⟩
  change (2.3102 : ℝ) - 0.0002 ≤ m at h1
  change m ≤ (2.2990 : ℝ) + 0.0007 at h2
  linarith

/-- The excess is more than ten times the larger bar. -/
theorem excess : (0.0103 : ℝ) ≤ mAtm - mChem := by
  obtain ⟨h1, _⟩ := atm_bar
  obtain ⟨_, h2⟩ := chem_bar
  change (2.3102 : ℝ) - 0.0002 ≤ mAtm at h1
  change mChem ≤ (2.2990 : ℝ) + 0.0007 at h2
  linarith

/-- Argon mole fraction implied by the two weighings (M_Ar = 39.948, M_N₂ = 28.0134). -/
noncomputable def xFrom (a c : ℝ) : ℝ := (a / c - 1) / (39.948 / 28.0134 - 1)

theorem argon_window : (0.0105 : ℝ) < xFrom mAtm mChem ∧ xFrom mAtm mChem < 0.0124 := by
  obtain ⟨ha1, ha2⟩ := atm_bar
  obtain ⟨hc1, hc2⟩ := chem_bar
  change (2.3102 : ℝ) - 0.0002 ≤ mAtm at ha1
  change mAtm ≤ (2.3102 : ℝ) + 0.0002 at ha2
  change (2.2990 : ℝ) - 0.0007 ≤ mChem at hc1
  change mChem ≤ (2.2990 : ℝ) + 0.0007 at hc2
  have hc : 0 < mChem := by linarith
  have hk : (0 : ℝ) < 39.948 / 28.0134 - 1 := by norm_num
  have hk1 : (39.948 : ℝ) / 28.0134 - 1 < 0.42604 := by norm_num
  have hk2 : (0.42603 : ℝ) < 39.948 / 28.0134 - 1 := by norm_num
  have hlo : (1.0044735 : ℝ) < mAtm / mChem := by
    rw [lt_div_iff₀ hc]; linarith
  have hhi : mAtm / mChem < 1.00528 := by
    rw [div_lt_iff₀ hc]; linarith
  unfold xFrom
  constructor
  · rw [lt_div_iff₀ hk]; linarith
  · rw [div_lt_iff₀ hk]; linarith

/-- The modern argon fraction of the N₂ + Ar remainder of dry air lies in the window. -/
theorem modern_argon_within : (0.0105 : ℝ) < 0.934 / (78.084 + 0.934) ∧ (0.934 : ℝ) / (78.084 + 0.934) < 0.0124 := by
  constructor <;> norm_num

theorem pure_nitrogen_excluded : xFrom mAtm mChem ≠ 0 := by
  have := argon_window.1; intro h; rw [h] at this; norm_num at this

theorem whole_air_fraction_excluded : xFrom mAtm mChem ≠ 0.00934 := by
  have := argon_window.1; intro h; rw [h] at this; norm_num at this

/-- Hydrogen hypothesis (Rayleigh's first guess): if chemical nitrogen were N₂ contaminated with H₂
(M_H₂ = 2.016), the needed H₂ mole fraction y = (1 − m_chem/m_atm)/(1 − M_H₂/M_N₂) at the
central values is between 0.52 % and 0.53 %, an amount Rayleigh could rule out chemically. -/
theorem hydrogen_fraction :
    (0.0052 : ℚ) < (1 - 2.2990 / 2.3102) / (1 - 2.016 / 28.0134) ∧
    (1 - 2.2990 / 2.3102 : ℚ) / (1 - 2.016 / 28.0134) < 0.0053 := by
  constructor <;> norm_num

end WikiPhysics.ListOfNobelPhysicsNominees
