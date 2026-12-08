import WikiPhysics.Basic

/-!
# Alexandru Proca — how heavy may the photon be?

* Experimental axiom: photon mass upper limit m_γ < 1 × 10⁻¹⁸ eV (PDG, from the solar-wind magnetic field,
  Ryutov 2007): m_γ ∈ [0, 10⁻¹⁸] eV.
* Theory: Maxwell's equations (the Proca equation with m = 0) — inside.
* Excluded: a Proca photon of 10⁻¹⁴ eV (Yukawa range ħc/mc² ≈ 2 × 10⁷ m ≈ 3 Earth radii).
* Worked identities: Lorenz condition from the Proca equation, Yukawa range, massive dispersion, the W boson coupling.
-/

namespace WikiPhysics.AlexandruProca

axiom mgamma : ℝ
axiom mgamma_bound : (⟨0, 1e-18⟩ : Bar).mem mgamma

theorem maxwell_within_bound : (⟨0, 1e-18⟩ : Bar).mem 0 := by constructor <;> norm_num

theorem heavy_photon_excluded : ¬ (⟨0, 1e-18⟩ : Bar).mem 1e-14 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Yukawa range ħc/(mc²) with ħc = 197.327 MeV fm = 1.97327 × 10⁻⁷ eV m: for 10⁻¹⁴ eV it is 1.97 × 10⁷ m. -/
theorem yukawa_range : (1.97327e-7 : ℝ) / 1e-14 = 1.97327e7 ∧ (3 : ℝ) < 1.97327e7 / 6.371e6 := by
  constructor <;> norm_num

/-- Proca: ∂_μF^{μν} + m²A^ν = 0 and antisymmetry ∂_ν∂_μF^{μν} = 0 give m² ∂_νA^ν = 0 (Lorenz condition for m ≠ 0). -/
theorem lorenz_condition (m divA : ℝ) (hm : m ≠ 0) (h : 0 + m ^ 2 * divA = 0) : divA = 0 := by
  have : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have h' : m ^ 2 * divA = 0 := by linarith
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact absurd h0 this
  · exact h0

/-- W boson: g² = 8 m_W² G_F/√2 with m_W = 80.369 GeV, G_F = 1.1663788 × 10⁻⁵ GeV⁻², √2 ∈ (1.414213, 1.414214). -/
theorem w_coupling (s : ℝ) (hs1 : 1.414213 < s) (hs2 : s < 1.414214) :
    0.6527 ^ 2 < 8 * 80.369 ^ 2 * 1.1663788e-5 / s ∧ 8 * 80.369 ^ 2 * 1.1663788e-5 / s < (0.6529 : ℝ) ^ 2 := by
  have hp : 0 < s := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.AlexandruProca
