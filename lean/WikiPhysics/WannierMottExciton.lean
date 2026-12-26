import WikiPhysics.Basic

/-!
# Wannier–Mott exciton (אקסיטון ואנייה–מוט)

No experimental axiom. Effective masses and dielectric constants (GaAs: 0.067, 0.5, ε = 12.9;
Cu₂O: μ = 0.38, ε = 7.5), the hydrogen Rydberg 13.6057 eV and Bohr radius 0.0529177 nm are
input numbers.

Exact checks:
* reduced mass `μ = m_e m_h/(m_e + m_h)` equals `1/(1/m_e + 1/m_h)`;
* hydrogen scaling: `Ry* = Ry μ/ε²` and `a* = a₀ ε/μ`, so `Ry* · a* = Ry a₀/ε` (independent of μ);
* GaAs: `μ = 0.0591 m_e`, `Ry*` between 4.82 and 4.84 meV, `a*` between 11.5 and 11.6 nm;
* Cu₂O: `Ry*` between 91.8 and 92.0 meV;
* 2D: `E_n = −Ry*/(n − 1/2)²`, so the ground state (n = 1) is 4 Ry*;
* oscillator strength `∝ 1/n³`: the n = 2 line is 8 times weaker than n = 1.
-/

namespace WikiPhysics.WannierMottExciton

theorem reduced_mass (me mh : ℝ) (he : me ≠ 0) (hh : mh ≠ 0) (hs : me + mh ≠ 0) :
    me * mh / (me + mh) = 1 / (1 / me + 1 / mh) := by
  rw [div_add_div _ _ he hh, one_div_div]
  ring

theorem product_invariant (Ry a0 μ ε : ℝ) (hμ : μ ≠ 0) (hε : ε ≠ 0) :
    (Ry * μ / ε ^ 2) * (a0 * ε / μ) = Ry * a0 / ε := by
  field_simp <;> ring

theorem gaas_mu : 0.0590 < 0.067 * 0.5 / (0.067 + 0.5 : ℝ) ∧ 0.067 * 0.5 / (0.067 + 0.5 : ℝ) < 0.0591 := by
  constructor <;> norm_num

/-- `Ry* = 13.6057 eV · μ/ε²` with `μ = 0.0335/0.567`, written without division:
`4.82 meV < Ry* < 4.84 meV`. -/
theorem gaas_rydberg :
    4.82e-3 * 12.9 ^ 2 * 0.567 < (13.6057 : ℝ) * 0.0335 ∧
      (13.6057 : ℝ) * 0.0335 < 4.84e-3 * 12.9 ^ 2 * 0.567 := by
  constructor <;> norm_num

/-- `a* = 0.0529177 nm · ε/μ`, written without division: `11.5 nm < a* < 11.6 nm`. -/
theorem gaas_radius :
    11.5 * 0.0335 < (0.0529177 : ℝ) * 12.9 * 0.567 ∧ (0.0529177 : ℝ) * 12.9 * 0.567 < 11.6 * 0.0335 := by
  constructor <;> norm_num

theorem cu2o_rydberg : 91.8e-3 < 13.6057 * 0.38 / (7.5 : ℝ) ^ 2 ∧ 13.6057 * 0.38 / (7.5 : ℝ) ^ 2 < 92.0e-3 := by
  constructor <;> norm_num

theorem two_d_ground (Ry : ℝ) : Ry / ((1 : ℝ) - 1 / 2) ^ 2 = 4 * Ry := by ring

theorem oscillator_ratio : (1 : ℝ) / 1 ^ 3 / (1 / 2 ^ 3) = 8 := by norm_num

end WikiPhysics.WannierMottExciton
