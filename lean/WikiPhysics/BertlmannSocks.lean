import WikiPhysics.Basic

/-!
# Bertlmann's socks (הגרביים של ברטלמן)

Experimental input (axiom): Aspect, Grangier & Roger (1982, PRL 49, 91):
`S = 2.697 ± 0.015` for polarisation-entangled photons; their quantum-mechanical
prediction for the actual polariser efficiencies, `2.70 ± 0.05`, is taken as input.

Checks:
* `washing_inequality`: for counts of sock types (eight non-negative numbers
  indexed by the three test outcomes), `N(0,90) ≤ N(0,45) + N(45,90)`;
* `chsh_deterministic`: for `A, A', B, B' ∈ {−1, 1}`,
  `|AB + AB' + A'B − A'B'| ≤ 2` (all 16 cases), so any average is bounded by 2;
* `singlet_probability`: `(1 − cos θ)/4 = ½ sin²(θ/2)`;
* `socks_violation`: with `sin²(22.5°) = (2 − √2)/4` and `sin²(45°) = 1/2`, the
  quantum left side `(2 − √2)/4` is less than the right side `1/4`;
* `tsirelson`: `4 · (√2/2) = 2√2 > 2`;
* `aspect_excludes_local` / `aspect_within_qm`: the measured bar lies above 2 and
  inside the quoted quantum prediction bar.
-/

namespace WikiPhysics.BertlmannSocks

open WikiPhysics

/-- `n x y z` = number of left socks with outcomes (0°, 45°, 90°) = (x, y, z). -/
theorem washing_inequality (n : Bool → Bool → Bool → ℝ) (h : ∀ x y z, 0 ≤ n x y z) :
    -- N(0,90) = n(0⁺, 90⁻), N(0,45) = n(0⁺, 45⁻), N(45,90) = n(45⁺, 90⁻)
    n true true false + n true false false ≤
      (n true false true + n true false false) + (n true true false + n false true false) := by
  have := h true false true; have := h false true false; linarith

theorem chsh_deterministic (A A' B B' : ℝ)
    (hA : A = 1 ∨ A = -1) (hA' : A' = 1 ∨ A' = -1) (hB : B = 1 ∨ B = -1) (hB' : B' = 1 ∨ B' = -1) :
    |A * B + A * B' + A' * B - A' * B'| ≤ 2 := by
  rcases hA with rfl | rfl <;> rcases hA' with rfl | rfl <;> rcases hB with rfl | rfl <;>
    rcases hB' with rfl | rfl <;> norm_num

theorem singlet_probability (θ : ℝ) : (1 - Real.cos θ) / 4 = 1 / 2 * Real.sin (θ / 2) ^ 2 := by
  have h : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [h]; linarith

theorem socks_violation : (2 - Real.sqrt 2) / 4 < 1 / 4 := by
  have h : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem tsirelson : 2 < 4 * (Real.sqrt 2 / 2) ∧ 4 * (Real.sqrt 2 / 2) = 2 * Real.sqrt 2 := by
  have h : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

def aspect_bar : Bar := pm 2.697 0.015
def qm_bar : Bar := pm 2.70 0.05
axiom S_meas : ℝ
axiom S_meas_in : aspect_bar.mem S_meas

theorem aspect_excludes_local : 2 < aspect_bar.lo := by
  simp only [aspect_bar, pm]; norm_num

theorem aspect_within_qm : qm_bar.lo ≤ aspect_bar.lo ∧ aspect_bar.hi ≤ qm_bar.hi := by
  simp only [aspect_bar, qm_bar, pm]; norm_num

end WikiPhysics.BertlmannSocks
