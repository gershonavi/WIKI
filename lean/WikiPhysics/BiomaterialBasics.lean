import WikiPhysics.Basic

/-!
# Biomaterial (ביו-חומר)

Exact statements:
* `cellular`: with `φ = (t/l)²` the bending stiffness `(t/l)⁴` is `φ²`; `flaw`: a flaw four times longer halves the
  strength; `lifetime`: `M₀ e^{-kt} = M_c` gives `t = ln(M₀/M_c)/k`; `half_lives`: ratio 8 is three half-lives;
* `root_release`: the released amount doubles when the time is quadrupled;
* the worked numbers.

No experimental axiom: the moduli, toughness, wear factor and half-life are rounded handbook values (from memory),
chosen to show the method; no published error bars were looked up. Not checked: the prefactors in the scaling laws.
-/

namespace WikiPhysics.BiomaterialBasics

noncomputable section

open Real

theorem cellular (t l : ℝ) : (t / l) ^ 4 = ((t / l) ^ 2) ^ 2 := by ring

theorem porosity : (0.40 : ℝ) ^ 2 * 110 < 18 ∧ 18 < (0.41 : ℝ) ^ 2 * 110 := by norm_num

theorem flaw (K a : ℝ) (ha : 0 ≤ a) : K / √(4 * a) = K / √a / 2 := by
  have : √(4 * a) = 2 * √a := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this, div_div, mul_comm]

/-- alumina: `(4/505)² < π · 2e-5 < (4/504)²`, the squared form of `σ = K/√(π a)` in MPa -/
theorem alumina : (4 / 505 : ℝ) ^ 2 < π * 2e-5 ∧ π * 2e-5 < (4 / 504 : ℝ) ^ 2 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  constructor
  · have : (4 / 505 : ℝ) ^ 2 < 3.1415 * 2e-5 := by norm_num
    linarith
  · have : (3.1416 : ℝ) * 2e-5 < (4 / 504 : ℝ) ^ 2 := by norm_num
    linarith

theorem lifetime (M0 Mc k t : ℝ) (h0 : 0 < M0) (hc : 0 < Mc) (hk : k ≠ 0) (h : M0 * exp (-(k * t)) = Mc) :
    t = log (M0 / Mc) / k := by
  have e : M0 / Mc = exp (k * t) := by
    rw [← h, Real.exp_neg]
    have := (exp_pos (k * t)).ne'
    field_simp
  rw [e, Real.log_exp]
  field_simp

theorem half_lives : (100 : ℝ) * (1 / 2) ^ 3 = 12.5 ∧ (3 * 4 : ℝ) = 12 := by norm_num

theorem root_release (C D t : ℝ) (ht : 0 ≤ D * t / π) :
    2 * C * √(4 * (D * t / π)) = 2 * (2 * C * √(D * t / π)) := by
  have : √(4 * (D * t / π)) = 2 * √(D * t / π) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; ring

theorem wear : (1e-6 * 2000 * 20000 : ℝ) = 40 ∧ (0.064 : ℝ) < 40 / (π * 14 ^ 2) ∧ 40 / (π * 14 ^ 2) < (0.066 : ℝ) := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have hp : (0 : ℝ) < π * 14 ^ 2 := by positivity
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem lens : (2 * (1.49 - 1.336) / 20 : ℝ) = 0.0154 ∧ (3.1 : ℝ) < (1.49 - 1) / (1.49 - 1.336) ∧
    ((1.49 - 1) / (1.49 - 1.336) : ℝ) < 3.2 := by norm_num

end

end WikiPhysics.BiomaterialBasics
