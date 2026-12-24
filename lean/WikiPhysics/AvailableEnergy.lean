import WikiPhysics.Basic

/-!
# Available energy — fixed target versus collider

The available energy is the invariant mass √s. For a beam of energy E on a target of mass m
at rest, s = m₁² + m² + 2mE (natural units, c = 1); for two head-on beams of energy E each,
with masses negligible, s = 4E².

* Data taken as given: proton mass 0.93827208816 GeV, electron mass 0.51099895 MeV (CODATA).
* Experimental axiom: the Z boson mass from the LEP line shape, 91.1876 ± 0.0021 GeV.
* `antiproton_threshold`: p + p → p + p + p + p̄ on a fixed target needs s ≥ (4m)², i.e. a beam
  kinetic energy T ≥ 6m — exactly (pure kinematics).
* `bevatron_above_threshold`: a 6.2 GeV proton beam (the Bevatron, 1955) is above it.
* `fixed_target_Z` (propagation only): making a Z on electrons at rest with a positron beam
  needs E ≥ m_Z²/(2mₑ), more than 8 × 10⁶ GeV for every m_Z in the bar — impossible with any
  accelerator, which is why LEP collided e⁺ and e⁻ head-on at ≈ 45.6 GeV each.
-/

namespace WikiPhysics.AvailableEnergy

def mp : ℝ := 0.93827208816
def me : ℝ := 0.51099895e-3

/-- s for a beam of mass m₁ and total energy E on a target of mass m₂ at rest. -/
def sFixed (m1 m2 E : ℝ) : ℝ := m1 ^ 2 + m2 ^ 2 + 2 * m2 * E

def mZBar : Bar := ⟨91.1876 - 0.0021, 91.1876 + 0.0021⟩
axiom mZ : ℝ
axiom mZ_measured : mZBar.mem mZ

/-- Threshold: with T = 6m, E = 7m and s = 16 m² = (4m)². -/
theorem antiproton_threshold (m : ℝ) : sFixed m m (m + 6 * m) = (4 * m) ^ 2 := by
  unfold sFixed; ring

theorem bevatron_above_threshold : (4 * mp) ^ 2 < sFixed mp mp (mp + 6.2) := by
  unfold sFixed mp; norm_num

theorem fixed_target_Z (m : ℝ) (hm : mZBar.mem m) : 8e6 < m ^ 2 / (2 * me) := by
  obtain ⟨h1, h2⟩ := hm
  norm_num [mZBar] at h1 h2
  unfold me
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith

end WikiPhysics.AvailableEnergy
