import WikiPhysics.Basic

/-!
# Breit equation (משוואת בריט)

Experimental input (axiom): the positronium ground-state hyperfine interval
measured by Ishida et al. (2014, Phys. Lett. B 734, 338):
`203.3942 ± 0.0021 GHz` (0.0016 statistical and 0.0013 systematic combined).

Theory: the lowest-order Breit-equation result plus virtual annihilation,
`ΔE = (4/12 + 3/12) α⁴ m_e c² = (7/12) α⁴ m_e c²`, with `α = 1/137.035999177`,
`m_e c² = 510998.95 eV` (CODATA, taken as input) and `h/e` from the exact SI
constants; the full QED value `203.3917 GHz` is taken as input.

Checks:
* `breit_sum`: Gaunt `−A` plus retardation `(A − C)/2` is `−(A + C)/2`;
* `parallel_electrons`: for parallel motion `A = β²`, `C = β² cos² θ`;
* `fraction_sum`: `4/12 + 3/12 = 7/12`;
* `lowest_order_freq`: `(7/12) α⁴ m_e c² / (h/e)` lies between 204.38 and 204.39 GHz;
* `lowest_order_excluded`: it lies far above **our** 2σ bar around the
  measurement (`±0.0042 GHz`);
* `full_theory_within_2sigma`: the full QED value lies in our 2σ bar (it is
  1.2σ from the 2014 value — stated honestly).
-/

namespace WikiPhysics.BreitEquation

open WikiPhysics

theorem breit_sum (A C : ℝ) : -A + (A - C) / 2 = -((A + C) / 2) := by ring

theorem parallel_electrons (β θ : ℝ) :
    -((β ^ 2 + β ^ 2 * Real.cos θ ^ 2) / 2) = -(β ^ 2 / 2) * (1 + Real.cos θ ^ 2) := by ring

theorem fraction_sum : (4 / 12 : ℚ) + 3 / 12 = 7 / 12 := by norm_num

noncomputable def alpha : ℝ := 1 / 137.035999177
def mec2 : ℝ := 510998.95

/-- Lowest-order splitting in GHz. -/
noncomputable def f0 : ℝ := 7 / 12 * alpha ^ 4 * mec2 / (h / e) / 1e9

theorem lowest_order_freq : 204.38 < f0 ∧ f0 < 204.39 := by
  constructor <;> norm_num [f0, alpha, mec2, h, e]

def ishida_bar : Bar := pm 203.3942 0.0021
def ishida2_bar : Bar := pm 203.3942 0.0042
axiom fHFS : ℝ
axiom fHFS_in : ishida_bar.mem fHFS

theorem lowest_order_excluded : ishida2_bar.hi < f0 := by
  have := lowest_order_freq.1
  simp only [ishida2_bar, pm]; linarith

def f_qed : ℝ := 203.3917

theorem full_theory_within_2sigma : ishida2_bar.mem f_qed := by
  constructor <;> norm_num [ishida2_bar, f_qed]

theorem full_theory_outside_1sigma : ¬ ishida_bar.mem f_qed := by
  simp only [ishida_bar, pm, f_qed]; norm_num

end WikiPhysics.BreitEquation
