import WikiPhysics.Basic

/-!
# Germanium — גרמניום

* `density_axiom`: measured density 5.327 g/cm³ (20 °C). The source gives no uncertainty; the bar ±0.005 is OURS.
  `density_within_error_bar`: eight atoms per cubic cell (a = 565.774 pm, M = 72.630) reproduce it.
* `halflife_axiom`: GERDA 2023, (2.022 ± 0.018 stat ± 0.038 syst)·10²¹ yr; the bar 0.042 is the published pair in quadrature, rounded.
  `decays_per_kg`: 2650–2800 decays per year in 1 kg of ⁷⁶Ge (ln 2 bounds from Mathlib).
* Band gap 0.661 eV, effective densities of states and mobilities are tabulated values (Ioffe NSM archive), used as given numbers.
  The exponential in n_i is not evaluated here.
-/

namespace WikiPhysics.GermaniumElement

noncomputable section

def cellDensity : ℝ := 8 * 72.630 / 602.214076 / (0.565774 ^ 3)

axiom density : ℝ
axiom density_axiom : |density - 5.327| ≤ 0.005

theorem density_within_error_bar : |cellDensity - 5.327| ≤ 0.005 := by
  unfold cellDensity; rw [abs_le]; constructor <;> norm_num

theorem mean_atomic_weight :
    |((0.205 * 69.924 + 0.274 * 71.922 + 0.0776 * 72.923 + 0.365 * 73.921 + 0.0775 * 75.921) / 0.9991 : ℝ) - 72.630| ≤ 0.008 := by
  rw [abs_le]; constructor <;> norm_num

theorem carriers_product (Nc Nv Ec Ev m kT : ℝ) (h : kT ≠ 0) :
    Nc * Real.exp (-(Ec - m) / kT) * (Nv * Real.exp (-(m - Ev) / kT)) = Nc * Nv * Real.exp (-(Ec - Ev) / kT) := by
  have e : -(Ec - Ev) / kT = -(Ec - m) / kT + -(m - Ev) / kT := by rw [← add_div]; congr 1; ring
  rw [e, Real.exp_add]; ring

theorem resistivity : |(1 / (1.602e-19 * 2.0e13 * (3900 + 1900)) : ℝ) - 54| < 1 := by
  rw [abs_lt]; constructor <;> norm_num

theorem absorption_edge : |(1239.84 / 0.661 : ℝ) - 1876| < 1 := by rw [abs_lt]; constructor <;> norm_num

theorem reflection : (((4 : ℝ) - 1) / (4 + 1)) ^ 2 = 0.36 ∧ ((2 : ℝ) - 1) / (2 + 1) = (4 - 2) / (4 + 2) ∧
    (10 : ℝ) / (4 * 2) = 1.25 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

axiom halfLife : ℝ
axiom halflife_axiom : |halfLife - 2.022| ≤ 0.042

/-- decays per year in one kilogram: (1000/75.92)·602.214 atoms (in 1e21) times ln 2 over T (in 1e21 yr) -/
theorem decays_per_kg : 2650 < 1000 / 75.92 * 602.214 * Real.log 2 / halfLife ∧
    1000 / 75.92 * 602.214 * Real.log 2 / halfLife < 2800 := by
  have h := abs_le.mp halflife_axiom
  have hp : 0 < halfLife := by linarith [h.1]
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor
  · rw [lt_div_iff₀ hp]; norm_num at l1 ⊢; linarith [h.2]
  · rw [div_lt_iff₀ hp]; norm_num at l2 ⊢; linarith [h.1]

theorem reduction_mass : |(1000 / 72.63 * 104.63 : ℝ) - 1441| < 1 := by rw [abs_lt]; constructor <;> norm_num

/-- Winkler 1886: chlorine content 66.173 %, with the old and the modern atomic weight of chlorine -/
theorem winkler : |(4 * 35.37 * 33.827 / 66.173 : ℝ) - 72.32| ≤ 0.045 ∧ |(4 * 35.45 * 33.827 / 66.173 : ℝ) - 72.49| < 0.01 := by
  refine ⟨?_, ?_⟩
  · rw [abs_le]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem mendeleev_mean : ((28 : ℝ) + 118) / 2 = 73 := by norm_num

end

end WikiPhysics.GermaniumElement
