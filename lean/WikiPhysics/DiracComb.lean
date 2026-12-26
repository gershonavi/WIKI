import Mathlib
import WikiPhysics.Basic

/-!
# Dirac potential comb (Kronig–Penney delta limit) (מסרק פוטנציאל דיראק)

**No experimental axiom**: the Dirac comb is a model; no measured quantity is reproduced.
What is proved is the algebra and the numerics of the article:

* `matching_to_dispersion`: from the two matching conditions at a delta,
  continuity `A s = B (z − c)` and the derivative jump (multiplied by `z`)
  `q A (z − c) = B (g z − q s)`, with `B ≠ 0`, follows `q (z − c)² = s (g z − q s)`.
  Here `s = sin qa`, `c = cos qa`, `z = e^{ika}` (the Bloch factor), `g = 2mα/ħ²`.
* `dispersion_algebra`: with `s² + c² = 1` this gives `q z² + q = (2cq + g s) z`, i.e.
  after division by `q z`: `z + 1/z = 2 cos qa + (g/q) sin qa`. The final step
  `z + 1/z = 2 cos ka` for `z = e^{ika}` is the standard identity and is not formalised here.
* `edge_pi`, `edge_two_pi`, `free_limit`: `f(π) = −1`, `f(2π) = 1` for every strength `P`
  (the states with nodes on the deltas are band edges), and `f = cos` when `P = 0`.
* `nfe_gap`: `4 P E₀ = 2α/a` with `P = mαa/ħ²`, `E₀ = ħ²/(2ma²)` — the weak-comb gap.
* `in_band`, `in_gap`: for `P = 3/2`, `qa = π − 1/2` is allowed (`|f| < 1`) and
  `qa = π + 1/2` is forbidden (`f < −1`): the first gap starts at `qa = π` and its upper edge
  lies above `π + 1/2`. The bounds on `cos(1/2)` and `sin(1/2)` used are elementary
  (`sin x ≤ x`, `sin x > x − x³/4`, `cos 2y = 1 − 2 sin² y`).
-/

namespace WikiPhysics.DiracComb

open Real

noncomputable section

/-- Right-hand side of the dispersion relation, `x = qa`. -/
def f (P x : ℝ) : ℝ := Real.cos x + P * Real.sin x / x

theorem matching_to_dispersion (q g s c z A B : ℂ) (hB : B ≠ 0)
    (hcont : A * s = B * (z - c)) (hjump : q * A * (z - c) = B * (g * z - q * s)) :
    q * (z - c) ^ 2 = s * (g * z - q * s) := by
  have hm : B * (q * (z - c) ^ 2) = B * (s * (g * z - q * s)) := by
    linear_combination s * hjump - q * (z - c) * hcont
  exact mul_left_cancel₀ hB hm

theorem dispersion_algebra (q g s c z : ℂ) (hsc : s ^ 2 + c ^ 2 = 1)
    (hq : q * (z - c) ^ 2 = s * (g * z - q * s)) :
    q * z ^ 2 + q = (2 * c * q + g * s) * z := by
  linear_combination hq - q * hsc

theorem edge_pi (P : ℝ) : f P π = -1 := by
  simp [f, Real.cos_pi, Real.sin_pi]

theorem edge_two_pi (P : ℝ) : f P (2 * π) = 1 := by
  simp [f, Real.cos_two_pi, Real.sin_two_pi]

theorem free_limit (x : ℝ) : f 0 x = Real.cos x := by
  simp [f]

theorem nfe_gap (m alpha a hb : ℝ) (hm : m ≠ 0) (ha : a ≠ 0) (hh : hb ≠ 0) :
    4 * (m * alpha * a / hb ^ 2) * (hb ^ 2 / (2 * m * a ^ 2)) = 2 * alpha / a := by
  first | (field_simp; ring) | field_simp

lemma sin_half_upper : Real.sin (1 / 2) ≤ 1 / 2 := by
  first | exact Real.sin_le (by norm_num) | exact (Real.sin_lt (by norm_num)).le

lemma sin_half_lower : (0.46875 : ℝ) < Real.sin (1 / 2) := by
  have hs := Real.sin_gt_sub_cube (x := 1 / 2) (by norm_num) (by norm_num)
  norm_num at hs ⊢
  linarith

lemma cos_half_lower : (0.875 : ℝ) ≤ Real.cos (1 / 2) := by
  have h2 : Real.cos (1 / 2) = 2 * Real.cos (1 / 4) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; norm_num
  have hs := Real.sin_sq_add_cos_sq (1 / 4 : ℝ)
  have hpos : 0 < Real.sin (1 / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hle : Real.sin (1 / 4) ≤ 1 / 4 := by
    first | exact Real.sin_le (by norm_num) | exact (Real.sin_lt (by norm_num)).le
  rw [h2]
  nlinarith

theorem in_gap : f (3 / 2) (π + 1 / 2) < -1 := by
  unfold f
  rw [show π + 1 / 2 = 1 / 2 + π by ring, Real.cos_add_pi, Real.sin_add_pi]
  have hc := cos_half_lower
  have hs := sin_half_lower
  have p2 := Real.pi_lt_d4
  have hp : 0 < 1 / 2 + π := by linarith [Real.pi_gt_three]
  have ht : (0.19 : ℝ) < 3 / 2 * Real.sin (1 / 2) / (1 / 2 + π) := by
    rw [lt_div_iff₀ hp]; linarith
  have hneg : 3 / 2 * -Real.sin (1 / 2) / (1 / 2 + π)
      = -(3 / 2 * Real.sin (1 / 2) / (1 / 2 + π)) := by ring
  first | (rw [hneg]; linarith) | linarith [hneg] | nlinarith [hneg]

theorem in_band : -1 < f (3 / 2) (π - 1 / 2) ∧ f (3 / 2) (π - 1 / 2) < 1 := by
  unfold f
  rw [Real.cos_pi_sub, Real.sin_pi_sub]
  have hc := cos_half_lower
  have hc1 := Real.cos_le_one (1 / 2)
  have hs := sin_half_lower
  have hsu := sin_half_upper
  have hp : 0 < π - 1 / 2 := by linarith [Real.pi_gt_three]
  have hpos : 0 < 3 / 2 * Real.sin (1 / 2) / (π - 1 / 2) := by
    exact div_pos (by linarith) hp
  have hlt : 3 / 2 * Real.sin (1 / 2) / (π - 1 / 2) < 1 := by
    rw [div_lt_one hp]; linarith [Real.pi_gt_three]
  constructor <;> linarith

end

end WikiPhysics.DiracComb
