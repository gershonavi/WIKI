import WikiPhysics.Basic

/-!
# מצב קשור — small exact results

* Outside a well (`V > E`), `ψ = e^{−κx}` solves `ψ'' = κ²ψ`: the state decays (genuine derivatives).
* The delta well `V = −α δ(x)`: the derivative jump `ψ'(0⁺) − ψ'(0⁻) = −(2mα/ħ²) ψ(0)` with
  `ψ = e^{−κ|x|}` gives `κ = mα/ħ²` and `E = −ħ²κ²/(2m) = −mα²/(2ħ²)`.
* Reduced mass: positronium is bound half as strongly as hydrogen.
* The Yukawa parameter `D = ƛ_χ/(ƛ₁ + ƛ₂) = μ/m_χ` (not `(m₁ + m₂)/m_χ`).
* The Z boson: about 97.2 proton masses and 178 000 electron masses.
-/

namespace WikiPhysics.BoundState
open WikiPhysics

/-- `d/dx e^{−κx} = −κ e^{−κx}`. -/
theorem decay_d1 (κ x : ℝ) :
    HasDerivAt (fun y => Real.exp (-κ * y)) (-κ * Real.exp (-κ * x)) x := by
  have h := ((hasDerivAt_id' x).const_mul (-κ)).exp
  exact h.congr_deriv (by ring)

/-- and the second derivative is `κ² e^{−κx}`: `ψ'' = κ² ψ`, exponential suppression. -/
theorem decay_d2 (κ x : ℝ) :
    HasDerivAt (fun y => -κ * Real.exp (-κ * y)) (κ ^ 2 * Real.exp (-κ * x)) x := by
  have h := (decay_d1 κ x).const_mul (-κ)
  exact h.congr_deriv (by ring)

/-- Delta well: the jump condition `−2κ = −2mα/ħ²` fixes `κ`, and then
`E = −ħ²κ²/(2m) = −mα²/(2ħ²)`. -/
theorem delta_well (m α hb κ : ℝ) (hm : m ≠ 0) (hh : hb ≠ 0) (hκ : -2 * κ = -(2 * m * α / hb ^ 2)) :
    -(hb ^ 2 * κ ^ 2 / (2 * m)) = -(m * α ^ 2 / (2 * hb ^ 2)) := by
  have : κ = m * α / hb ^ 2 := by linarith
  subst this
  field_simp <;> ring

/-- Reduced mass of two equal masses is half the mass; so positronium's binding energy is half
of hydrogen's (with an infinitely heavy proton): 13.6057 / 2 ≈ 6.80 eV. -/
theorem reduced_equal (m : ℝ) (hm : m ≠ 0) : m * m / (m + m) = m / 2 := by
  have h2 : m + m ≠ 0 := by
    intro h; apply hm; linarith
  field_simp <;> ring

theorem positronium : (13.6057 : ℝ) / 2 = 6.80285 := by norm_num

/-- Yukawa: with reduced Compton wavelengths `ƛ = ħ/(mc)`, the ratio of the force range to the
Bohr radius `(ƛ₁ + ƛ₂)/α` is `α ƛ_χ/(ƛ₁ + ƛ₂) = α · m₁m₂/((m₁ + m₂) m_χ) = α μ/m_χ`. -/
theorem yukawa_D (α m1 m2 mχ : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) (hχ : 0 < mχ) :
    α * (1 / mχ) / (1 / m1 + 1 / m2) = α * (m1 * m2 / (m1 + m2)) / mχ := by
  have a : m1 ≠ 0 := ne_of_gt h1
  have b : m2 ≠ 0 := ne_of_gt h2
  have c : mχ ≠ 0 := ne_of_gt hχ
  have d : m1 + m2 ≠ 0 := by positivity
  field_simp <;> ring

/-- Z boson mass `91.1876 ± 0.0021 GeV` (measured). -/
axiom m_Z : ℝ
axiom m_Z_bar : (pm 91.1876 0.0021).mem m_Z

/-- About 97.2 proton masses (0.938272 GeV) and 178 000 electron masses (0.000510999 GeV). -/
theorem z_ratios : 97.1 < m_Z / 0.938272 ∧ m_Z / 0.938272 < 97.3 ∧
    178000 < m_Z / 0.000510999 ∧ m_Z / 0.000510999 < 179000 := by
  obtain ⟨a, b⟩ := m_Z_bar
  simp only [pm] at a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- For two protons bound by Z exchange, `D = α_Z μ/m_Z` is tiny (with `α_Z ≈ 0.034`,
`μ = m_p/2`): far below the threshold 0.84 — no weak-force bound states. -/
theorem z_no_bound : (0.034 : ℝ) * (0.938272 / 2) / 91.1876 < 0.001 := by norm_num

end WikiPhysics.BoundState
