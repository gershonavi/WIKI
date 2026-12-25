import WikiPhysics.Basic

/-!
# Chirality (physics) (כיראליות בפיזיקה)

**Experimental axiom:** the branching-ratio ratio
`R_{e/μ} = Γ(π⁺→e⁺ν(γ))/Γ(π⁺→μ⁺ν(γ)) = (1.2344 ± 0.0030)·10⁻⁴` (PIENU 2015, published
uncertainty).
* `tree_outside_error_bar`: the tree-level V−A prediction, which is pure chirality (helicity)
  suppression, `(m_e/m_μ)² ((m_π² − m_e²)/(m_π² − m_μ²))² ∈ (1.2833, 1.2834)·10⁻⁴`, lies
  outside the bar (radiative corrections of −3.75 % are missing);
* `sm_within_error_bar`: the full Standard-Model value `1.2352·10⁻⁴` (Marciano–Sirlin,
  Cirigliano–Rosell; quoted, not derived here) lies inside.

Exact checks:
* `wrong_helicity_sum`: for a left-chiral massive fermion with speed β the helicity
  probabilities `(1+β)/2` and `(1−β)/2` add up to 1, and `wrong_helicity_vanishes`: the
  wrong-helicity probability is 0 exactly when `β = 1` (massless);
* `beta_electron`: an electron with 1 MeV kinetic energy has `γ = 1 + 1/0.51099895` and
  `β² = 1 − 1/γ² ∈ (0.8856, 0.8857)`.
-/

namespace WikiPhysics.ChiralityPhysics

open WikiPhysics

noncomputable def me : ℝ := 0.51099895
noncomputable def mmu : ℝ := 105.6583755
noncomputable def mpi : ℝ := 139.57039

noncomputable def Rtree : ℝ := (me / mmu) ^ 2 * ((mpi ^ 2 - me ^ 2) / (mpi ^ 2 - mmu ^ 2)) ^ 2

theorem rtree_value : (1.2833e-4:ℝ) < Rtree ∧ Rtree < 1.2834e-4 := by
  simp only [Rtree, me, mmu, mpi]
  constructor <;> norm_num

axiom Rexp : ℝ
noncomputable def pienuBar : Bar := pm 1.2344e-4 0.0030e-4
axiom Rexp_bar : pienuBar.mem Rexp

theorem tree_outside_error_bar : pienuBar.hi < Rtree := by
  have h := rtree_value.1
  show (1.2344e-4:ℝ) + 0.0030e-4 < Rtree
  linarith

theorem sm_within_error_bar : pienuBar.mem 1.2352e-4 := by
  show (1.2344e-4:ℝ) - 0.0030e-4 ≤ 1.2352e-4 ∧ (1.2352e-4:ℝ) ≤ 1.2344e-4 + 0.0030e-4
  constructor <;> norm_num

theorem wrong_helicity_sum (β : ℝ) : (1 + β) / 2 + (1 - β) / 2 = 1 := by ring

theorem wrong_helicity_vanishes (β : ℝ) : (1 - β) / 2 = 0 ↔ β = 1 := by
  constructor <;> intro h <;> linarith

theorem beta_electron :
    (0.8856:ℝ) < 1 - 1 / (1 + 1 / 0.51099895) ^ 2 ∧ 1 - 1 / (1 + 1 / (0.51099895:ℝ)) ^ 2 < 0.8857 := by
  constructor <;> norm_num

end WikiPhysics.ChiralityPhysics
