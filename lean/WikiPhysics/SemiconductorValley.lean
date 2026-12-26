import WikiPhysics.Basic

/-!
# Valley (semiconductor physics) (עמק)

No experimental axiom. The longitudinal and transverse masses (Si 0.916 and 0.19; Ge 1.59 and 0.082,
in units of m_e) and the valley numbers (6 for Si, 4 for Ge) are input numbers.

Exact checks:
* density-of-states mass of g ellipsoidal valleys: `m_d³ = g² m_l m_t²`; for Si `g² m_l m_t² = 1.1904336`,
  between `1.059³` and `1.061³`; for Ge `0.17105856`, between `0.555³` and `0.556³`;
* conductivity mass `m_c = 3/(1/m_l + 2/m_t) = 3 m_l m_t/(m_t + 2 m_l)`: Si between 0.258 and 0.259, Ge between 0.1199 and 0.1200;
* for an isotropic single valley (m_l = m_t = m) both reduce to m.
-/

namespace WikiPhysics.SemiconductorValley

theorem si_dos_mass : (6 : ℝ) ^ 2 * 0.916 * 0.19 ^ 2 = 1.1904336 ∧
    (1.059 : ℝ) ^ 3 < 1.1904336 ∧ (1.1904336 : ℝ) < 1.061 ^ 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem ge_dos_mass : (4 : ℝ) ^ 2 * 1.59 * 0.082 ^ 2 = 0.17105856 ∧
    (0.555 : ℝ) ^ 3 < 0.17105856 ∧ (0.17105856 : ℝ) < 0.556 ^ 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- `m_c = 3 m_l m_t/(m_t + 2 m_l)`; Si bounds written without division. -/
theorem si_cond_mass :
    0.258 * (0.19 + 2 * 0.916) < (3 : ℝ) * 0.916 * 0.19 ∧ (3 : ℝ) * 0.916 * 0.19 < 0.259 * (0.19 + 2 * 0.916) := by
  constructor <;> norm_num

/-- Ge bounds written without division. -/
theorem ge_cond_mass :
    0.1199 * (0.082 + 2 * 1.59) < (3 : ℝ) * 1.59 * 0.082 ∧ (3 : ℝ) * 1.59 * 0.082 < 0.1200 * (0.082 + 2 * 1.59) := by
  constructor <;> norm_num

theorem cond_mass_form (ml mt : ℝ) (hl : ml ≠ 0) (ht : mt ≠ 0) (hs : mt + 2 * ml ≠ 0) :
    3 / (1 / ml + 2 / mt) = 3 * ml * mt / (mt + 2 * ml) := by
  rw [div_add_div _ _ hl ht]
  rw [div_div_eq_mul_div]
  ring

theorem isotropic_limit (m : ℝ) (hm : m ≠ 0) : 3 / (1 / m + 2 / m) = m ∧ m * m ^ 2 = m ^ 3 := by
  constructor
  · field_simp <;> ring
  · ring

end WikiPhysics.SemiconductorValley
