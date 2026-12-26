import WikiPhysics.Basic

/-!
# Electron–hole liquid (נוזל אלקטרונים-חורים)

No experimental axiom. The equilibrium densities and lifetimes of the liquid in Ge and Si quoted
in the article are literature values used as input numbers, not verified data.

Exact checks:
* the Hartree–Fock-type energy `a x² - b x` (with `x = 1/r_s`, `a, b > 0`) is never below
  `-b²/(4a)`, written without division as `-b² ≤ 4a(a x² - b x)`;
* for the toy model (`a = 4 × 2.21 × 2`, `b = 4 × 0.916 × 2`, exciton Rydbergs, equal masses) that
  bound is above `-0.8`, i.e. above the free-exciton energy `-1`: Hartree–Fock alone does not
  bind the liquid;
* Auger consistency: `1/(τ n₀²)` for Ge (`τ = 40 μs`, `n₀ = 2.4 × 10¹⁷ cm⁻³`) lies between
  4.3 × 10⁻³¹ and 4.4 × 10⁻³¹ cm⁶/s, and for Si (`τ = 0.15 μs`, `n₀ = 3.3 × 10¹⁸ cm⁻³`) between
  6.1 × 10⁻³¹ and 6.2 × 10⁻³¹ cm⁶/s.
-/

namespace WikiPhysics.ElectronHoleLiquid

theorem quadratic_lower_bound (a b x : ℝ) : -b ^ 2 ≤ 4 * a * (a * x ^ 2 - b * x) := by
  nlinarith [sq_nonneg (2 * a * x - b)]

theorem hartree_fock_unbound (x : ℝ) :
    (-0.8 : ℝ) < (4 * 2.21 * 2) * x ^ 2 - (4 * 0.916 * 2) * x := by
  nlinarith [sq_nonneg (x - (4 * 0.916 * 2) / (2 * (4 * 2.21 * 2)))]

theorem auger_Ge :
    (4.3e-31 : ℝ) < 1 / (40e-6 * (2.4e17) ^ 2) ∧ 1 / (40e-6 * (2.4e17) ^ 2) < (4.4e-31 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem auger_Si :
    (6.1e-31 : ℝ) < 1 / (1.5e-7 * (3.3e18) ^ 2) ∧ 1 / (1.5e-7 * (3.3e18) ^ 2) < (6.2e-31 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.ElectronHoleLiquid
