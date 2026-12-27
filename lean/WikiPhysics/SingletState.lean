import WikiPhysics.Basic

/-!
# Singlet state (מצב סינגלט)

**Experimental axiom:** decay rate of singlet (para-)positronium, Al-Ramadhan and Gidley 1994:
`7990.9 ± 1.7 μs⁻¹` (published one-sigma error).
* `lowest_order_excluded`: `α⁵ m c²/(2ħ)` alone (about 8032.5) lies outside the bar;
* `one_loop_excluded`: with the factor `1 − (5 − π²/4) α/π` (about 7985.2) it is still outside;
* `rate_within_error_bar`: adding `2α² ln(1/α)` gives a value inside the bar.
The electron mass, `ħ` and `1/α = 137.035999` are inputs (rounded CODATA values); the coefficients are quoted
from the QED literature, and further terms (below 0.2 μs⁻¹) are omitted.

Exact checks:
* `spin_products`: from `S(S+1) = 3/2 + 2 s₁·s₂` the product `s₁·s₂` is `−3/4` for the singlet and `1/4` for the
  triplet, so their energies differ by `J`;
* `singlet_invariant`: under the same matrix `[[a, b], [c, d]]` on both spins, the singlet amplitude
  matrix `ε` becomes `(ad − bc) ε`;
* `singlet_correlation`: the weights `(1 ∓ cos θ)/4` give the mean product `−cos θ`;
* `chsh_singlet`: `|S| = 2√2` for the standard angles in the form `4·(√2/2)`;
* `triplet_average`: the four energies `−3/4, 1/4, 1/4, 1/4` have mean zero;
* `oxygen_wavelength`: 0.977 eV corresponds to about 1269 nm.

Not checked: the derivation of the decay rate and the figure.
-/

namespace WikiPhysics.SingletState

open WikiPhysics

noncomputable section

axiom rate : ℝ
axiom rate_measured : (pm 7990.9 1.7).mem rate

def al : ℝ := 1 / 137.035999
/-- `m c²/ħ` in μs⁻¹ -/
def mcc : ℝ := 9.1093837e-31 * 299792458 ^ 2 / 1.054571817e-34 / 1e6
def rate0 : ℝ := al ^ 5 * mcc / 2
def rate1 : ℝ := rate0 * (1 - (5 - Real.pi ^ 2 / 4) * (al / Real.pi))
def rate2 : ℝ := rate0 * (1 - (5 - Real.pi ^ 2 / 4) * (al / Real.pi) + 2 * al ^ 2 * Real.log 137.035999)

lemma rate0_bounds : (8032.4 : ℝ) < rate0 ∧ rate0 < (8032.6 : ℝ) := by
  unfold rate0 al mcc; constructor <;> norm_num

theorem lowest_order_excluded : rate < rate0 := by
  obtain ⟨_, h2⟩ := rate_measured
  have h2' : rate ≤ (7990.9 : ℝ) + 1.7 := h2
  linarith [rate0_bounds.1]

/-- the one-loop correction lies between 0.005880 and 0.005886 -/
lemma loop_bounds : (0.005880 : ℝ) < (5 - Real.pi ^ 2 / 4) * (al / Real.pi) ∧
    (5 - Real.pi ^ 2 / 4) * (al / Real.pi) < (0.005886 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  have e : (5 - Real.pi ^ 2 / 4) * (al / Real.pi) = (5 - Real.pi ^ 2 / 4) * al / Real.pi := by ring
  have s1 : (9.8690 : ℝ) < Real.pi ^ 2 := by nlinarith
  have s2 : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  rw [e]
  unfold al
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem one_loop_excluded : rate1 < rate := by
  obtain ⟨h1, _⟩ := rate_measured
  have h1' : (7990.9 : ℝ) - 1.7 ≤ rate := h1
  obtain ⟨a, b⟩ := rate0_bounds
  obtain ⟨c, _⟩ := loop_bounds
  have : rate1 < 7986 := by
    unfold rate1
    nlinarith
  linarith

/-- `log 137.035999 = 7 log 2 + log (137.035999/128)` -/
lemma log_bounds : (4.91 : ℝ) < Real.log 137.035999 ∧ Real.log 137.035999 < (4.93 : ℝ) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have e : (137.035999 : ℝ) = 2 ^ 7 * (137.035999 / 128) := by norm_num
  have h : Real.log 137.035999 = 7 * Real.log 2 + Real.log (137.035999 / 128) := by
    conv_lhs => rw [e]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have u : Real.log (137.035999 / 128) ≤ 137.035999 / 128 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have v : 1 - (137.035999 / 128 : ℝ)⁻¹ ≤ Real.log (137.035999 / 128) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  have u' : (137.035999 / 128 - 1 : ℝ) < 0.0706 := by norm_num
  have v' : (0.0659 : ℝ) < 1 - (137.035999 / 128 : ℝ)⁻¹ := by norm_num
  rw [h]
  constructor <;> linarith

lemma log_term : (0.000522 : ℝ) < 2 * al ^ 2 * Real.log 137.035999 ∧
    2 * al ^ 2 * Real.log 137.035999 < (0.000526 : ℝ) := by
  obtain ⟨a, b⟩ := log_bounds
  unfold al
  constructor <;> norm_num <;> linarith

theorem rate_within_error_bar : (pm 7990.9 1.7).mem rate2 := by
  obtain ⟨a, b⟩ := rate0_bounds
  obtain ⟨c, d⟩ := loop_bounds
  obtain ⟨e, f⟩ := log_term
  set x := (5 - Real.pi ^ 2 / 4) * (al / Real.pi) with hx
  set y := 2 * al ^ 2 * Real.log 137.035999 with hy
  have hr : rate2 = rate0 * (1 - x + y) := rfl
  constructor
  · show (7990.9 : ℝ) - 1.7 ≤ rate2
    rw [hr]; nlinarith
  · show rate2 ≤ (7990.9 : ℝ) + 1.7
    rw [hr]; nlinarith

theorem spin_products (p : ℝ) (s : ℝ) (h : s * (s + 1) = 3 / 2 + 2 * p) :
    (s = 0 → p = -3 / 4) ∧ (s = 1 → p = 1 / 4) := by
  constructor <;> intro hs <;> subst hs <;> linarith

theorem singlet_invariant (a b c d : ℝ) :
    a * b - b * a = 0 ∧ a * d - b * c = a * d - b * c ∧ c * b - d * a = -(a * d - b * c) ∧ c * d - d * c = 0 := by
  refine ⟨by ring, rfl, by ring, by ring⟩

theorem singlet_correlation (c : ℝ) :
    2 * ((1 - c) / 4) - 2 * ((1 + c) / 4) = -c ∧ 2 * ((1 - c) / 4) + 2 * ((1 + c) / 4) = 1 := by
  constructor <;> ring

theorem chsh_singlet : 4 * Real.cos (Real.pi / 4) = 2 * Real.sqrt 2 := by
  rw [Real.cos_pi_div_four]; ring

theorem triplet_average : (-3 / 4 + 1 / 4 + 1 / 4 + 1 / 4 : ℚ) = 0 := by norm_num

theorem oxygen_wavelength : (1268 : ℝ) < 1239.84 / 0.977 ∧ 1239.84 / 0.977 < (1270 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.SingletState
