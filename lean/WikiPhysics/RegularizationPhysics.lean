import WikiPhysics.Basic

/-!
# Regularization in physics (רגולריזציה)

**Experimental axiom:** the Casimir force coefficient between parallel plates, `F/S = K/d⁴`, measured by
Bressi, Carugno, Onofrio and Ruoso (Phys. Rev. Lett. 88, 041804, 2002): `K = (1.22 ± 0.18) × 10⁻²⁷ N m²` (published error).
* `casimir_within_error_bar`: the regularized theory `K = π² ħ c/240 = π h c/480` falls inside the bar.
The coefficient `1/240` is quoted; the article derives only the one-dimensional case (`1/24`).

Exact checks:
* `regulated_sum`: `Σ n xⁿ = x/(1−x)²` for `|x| < 1`;
* `sum_at_tenth`: with `x = e^{−0.1}` the sum minus `100` lies between `−0.085` and `−0.082` (compare `−1/12 = −0.0833…`);
* `radial_primitive`: `ln(x+m²) + m²/(x+m²)` is a primitive of `x/(x+m²)²`, the integrand of the one-loop integral;
* `pauli_villars_difference`: the difference of two regulated integrals does not contain the regulator mass;
* `field_energy`: the field energy of a charged shell at 1 fm is about 0.72 MeV, and equals 0.511 MeV near 1.41 fm.

Not checked: the limit `ε → 0`, dimensional regularization, and the figure.
-/

namespace WikiPhysics.RegularizationPhysics

open WikiPhysics

noncomputable section

/-- Casimir coefficient in units of 1e-27 N m² -/
axiom K : ℝ
axiom K_measured : (pm 1.22 0.18).mem K

def Ktheory : ℝ := Real.pi * WikiPhysics.h * WikiPhysics.c / 480 / 1e-27

theorem Ktheory_bounds : (1.299 : ℝ) < Ktheory ∧ Ktheory < (1.301 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold Ktheory WikiPhysics.h WikiPhysics.c
  constructor <;> norm_num <;> linarith

theorem casimir_within_error_bar : (pm 1.22 0.18).mem Ktheory := by
  obtain ⟨a, b⟩ := Ktheory_bounds
  constructor
  · show (1.22 : ℝ) - 0.18 ≤ Ktheory
    linarith
  · show Ktheory ≤ (1.22 : ℝ) + 0.18
    linarith

theorem regulated_sum (x : ℝ) (hx : ‖x‖ < 1) : ∑' n : ℕ, (n : ℝ) * x ^ n = x / (1 - x) ^ 2 :=
  tsum_coe_mul_geometric_of_norm_lt_one hx

lemma exp_bounds : (0.904837 : ℝ) < Real.exp (-0.1) ∧ Real.exp (-0.1) < (0.904838 : ℝ) := by
  have h := Real.exp_bound (x := (-0.1 : ℝ)) (by rw [abs_le]; constructor <;> norm_num) (n := 6) (by norm_num)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg, abs_of_pos] at h
  obtain ⟨h1, h2⟩ := h
  constructor <;> linarith

theorem sum_at_tenth (x : ℝ) (hx : x = Real.exp (-0.1)) :
    (-0.085 : ℝ) < x / (1 - x) ^ 2 - 100 ∧ x / (1 - x) ^ 2 - 100 < (-0.082 : ℝ) := by
  obtain ⟨a, b⟩ := exp_bounds
  rw [← hx] at a b
  have hp : 0 < (1 - x) ^ 2 := by have : 0 < 1 - x := by linarith
                                  positivity
  have l : (99.915 : ℝ) < x / (1 - x) ^ 2 := by
    rw [lt_div_iff₀ hp]; nlinarith
  have u : x / (1 - x) ^ 2 < (99.918 : ℝ) := by
    rw [div_lt_iff₀ hp]; nlinarith
  constructor <;> linarith

theorem radial_primitive (x M : ℝ) (h : 0 < x + M) :
    HasDerivAt (fun x : ℝ => Real.log (x + M) + M * (x + M)⁻¹) (x / (x + M) ^ 2) x := by
  have h0 : HasDerivAt (fun x : ℝ => x + M) 1 x := (hasDerivAt_id x).add_const M
  have h1 := h0.log h.ne'
  have h2 := (h0.inv h.ne').const_mul M
  have h3 := h1.add h2
  have hne := h.ne'
  convert h3 using 1
  field_simp
  ring

theorem pauli_villars_difference (m1 m2 L : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) (hL : 0 < L) :
    Real.log (L / m1) - Real.log (L / m2) = Real.log (m2 / m1) := by
  rw [Real.log_div hL.ne' h1.ne', Real.log_div hL.ne' h2.ne', Real.log_div h2.ne' h1.ne']; ring

/-- `e²/(8πε₀ r)` in MeV for `r` in fm is `0.72/r`; here `e/(8πε₀)·10¹⁵/10⁶` -/
def shell : ℝ := 1.602176634e-19 / (8 * Real.pi * 8.8541878e-12) / 1e-15 / 1e6

theorem field_energy : (0.7199 : ℝ) < shell ∧ shell < (0.7201 : ℝ) ∧
    (0.510 : ℝ) < 0.72 / 1.41 ∧ 0.72 / 1.41 < (0.512 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  have e : shell = (1.602176634e-19 / (8 * 8.8541878e-12) / 1e-15 / 1e6) / Real.pi := by
    unfold shell; field_simp
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [e, lt_div_iff₀ hp]; norm_num; linarith
  · rw [e, div_lt_iff₀ hp]; norm_num; linarith

end

end WikiPhysics.RegularizationPhysics
