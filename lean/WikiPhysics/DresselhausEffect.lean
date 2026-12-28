import WikiPhysics.Basic

/-!
# Dresselhaus effect (אפקט דרסלהאוס)

Exact statements (the spin components are treated as commuting symbols, enough for terms linear in the spin):
* `linear_mirror`: `k·σ` changes sign under the mirror x ↔ y, so it is forbidden;
* `cubic_mirror`, `cubic_c2`, `cubic_c3`: the cubic invariant is unchanged by the mirror and the two rotations;
* `odd`: it is odd in k (time reversal);
* `zero_100`, `zero_111`, `split_110`: no splitting along [100] and [111], `|κ| = k³/2` along [110];
* `well`: the average over the well, `rashba`: the combined field, `helix`: fixed direction at α = β.

Experiment (axiom): `gamma`, |γ| = 11 ± 2 eV Å³ for GaAs wells (Walser et al., PRB 86, 195309, 2012; published error).
`beta30`: measured β₁ = 1.2 meV Å for the 30 nm well (same paper, table I); its bar ± 0.2 is **ours**.
`beta30_within_error_bar`: `γ(π/w)²` with the central γ lies inside; `deep_well_10nm_outside`: for the 10 nm well (measured
5.2 meV Å) the same formula exceeds 8 meV Å for every γ in the bar.

Not checked: the k·p derivation of γ, the spin relaxation argument, the size of the g factor.
-/

namespace WikiPhysics.DresselhausEffect

noncomputable section

open Real

def lin (x y z a b c : ℝ) : ℝ := x * a + y * b + z * c
def cub (x y z a b c : ℝ) : ℝ := a * x * (y ^ 2 - z ^ 2) + b * y * (z ^ 2 - x ^ 2) + c * z * (x ^ 2 - y ^ 2)

theorem linear_mirror (x y z a b c : ℝ) : lin y x z (-b) (-a) (-c) = -lin x y z a b c := by
  unfold lin; ring
theorem cubic_mirror (x y z a b c : ℝ) : cub y x z (-b) (-a) (-c) = cub x y z a b c := by
  unfold cub; ring
theorem cubic_c2 (x y z a b c : ℝ) : cub (-x) (-y) z (-a) (-b) c = cub x y z a b c := by
  unfold cub; ring
theorem cubic_c3 (x y z a b c : ℝ) : cub y z x b c a = cub x y z a b c := by
  unfold cub; ring
theorem odd (x y z a b c : ℝ) : cub (-x) (-y) (-z) a b c = -cub x y z a b c := by
  unfold cub; ring

/-- `|κ|²` -/
def ksq (x y z : ℝ) : ℝ := (x * (y ^ 2 - z ^ 2)) ^ 2 + (y * (z ^ 2 - x ^ 2)) ^ 2 + (z * (x ^ 2 - y ^ 2)) ^ 2

theorem zero_100 (k : ℝ) : ksq k 0 0 = 0 := by unfold ksq; ring
theorem zero_111 (a : ℝ) : ksq a a a = 0 := by unfold ksq; ring
/-- along [110] with components `a, a, 0`: `4|κ|² = (k²)³` -/
theorem split_110 (a : ℝ) : 4 * ksq a a 0 = (a ^ 2 + a ^ 2) ^ 3 := by unfold ksq; ring

/-- average over a state with `⟨k_z⟩ = 0`, `⟨k_z²⟩ = q`: linear part plus cubic part -/
theorem well (x y a b g q : ℝ) :
    g * (a * x * (y ^ 2 - q) + b * y * (q - x ^ 2)) = g * q * (y * b - x * a) + g * x * y * (y * a - x * b) := by
  ring

theorem rashba (α β x y : ℝ) :
    (α * y - β * x) ^ 2 + (β * y - α * x) ^ 2 = (α ^ 2 + β ^ 2) * (x ^ 2 + y ^ 2) - 4 * α * β * (x * y) := by
  ring

theorem helix (α x y : ℝ) : α * y - α * x = α * (y - x) ∧
    (α * y - α * x) ^ 2 + (α * y - α * x) ^ 2 = 2 * α ^ 2 * (y - x) ^ 2 := by
  constructor <;> ring

axiom gamma : ℝ
axiom gamma_bar : (pm 11 2).mem gamma
axiom beta30 : ℝ
axiom beta30_bar : (pm 1.2 0.2).mem beta30

/-- `γ(π/w)²` in meV Å, `w` in Å -/
def deep (g w : ℝ) : ℝ := g * (π / w) ^ 2 * 1000

lemma pi_sq : (9.869 : ℝ) < π ^ 2 ∧ π ^ 2 < (9.870 : ℝ) := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  constructor <;> nlinarith

theorem beta30_within_error_bar : (pm 1.2 0.2).mem (deep 11 300) := by
  obtain ⟨a, b⟩ := pi_sq
  have e : deep 11 300 = π ^ 2 * (11 * 1000 / 300 ^ 2) := by unfold deep; ring
  constructor
  · show (1.2 : ℝ) - 0.2 ≤ deep 11 300
    rw [e]; linarith
  · show deep 11 300 ≤ (1.2 : ℝ) + 0.2
    rw [e]; linarith

theorem deep_well_10nm_outside : 8 < deep gamma 100 := by
  have h : (11 : ℝ) - 2 ≤ gamma := gamma_bar.1
  obtain ⟨a, b⟩ := pi_sq
  have e : deep gamma 100 = gamma * π ^ 2 * (1 / 10) := by unfold deep; ring
  rw [e]
  nlinarith

/-- spin helix length in Å: between 3.57e4 and 3.58e4 -/
theorem helix_length : (3.57e4 : ℝ) < π * 113.7 / (2 * 0.005) ∧ π * 113.7 / (2 * 0.005) < (3.58e4 : ℝ) := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  constructor <;> norm_num <;> linarith

end

end WikiPhysics.DresselhausEffect
