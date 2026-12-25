import WikiPhysics.Basic

/-!
# Bogoliubov–Parasyuk theorem (משפט בוגוליובוב–פרסיוק)

The theorem itself (finiteness of the R-operation) is not formalised here.
What is checked:

* **Power counting** (exact): in φ⁴ theory in 4D, `ω = 4L − 2I` with
  `L = I − V + 1` and `4V = E + 2I` gives `ω = 4 − E`, independent of the
  number of loops; in QED, `ω = 4L − 2I_γ − I_e` gives `ω = 4 − E_γ − (3/2)E_e`.
* The subtraction kernel `1/(k+p) − 1/(k+μ) = (μ−p)/((k+p)(k+μ))`, which
  improves convergence by one power of `k`.
* **Experimental check of renormalized perturbation theory**: the electron
  anomalous magnetic moment.  Experimental inputs (axioms):
  `α⁻¹ = 137.035999177(21)` (CODATA 2022) and
  `a_e = 0.00115965218059(13)` (Fan et al. 2023).
  Theory inputs: the QED coefficients `C₂ = −0.328478965579`,
  `C₃ = 1.181241456587`, `C₄ = −1.9113` (each a finite number only because
  of the R-operation; they are *not* derived here).
  The truncated series is compared with *our* tolerance bars, because the
  truncation error (5-loop, hadronic and weak terms, ~10⁻¹²) is far larger
  than the 1.3·10⁻¹³ experimental bar:
  - 1 loop and 2 loops are excluded at ±10⁻¹⁰;
  - 3 loops is within ±10⁻¹⁰; 4 loops is within ±10⁻¹¹.
-/

namespace WikiPhysics.BogoliubovParasyuk

open WikiPhysics

/-- φ⁴ power counting. -/
theorem phi4_degree (L I V E : ℤ) (hL : L = I - V + 1) (hV : 4 * V = E + 2 * I) :
    4 * L - 2 * I = 4 - E := by
  subst hL; linarith

/-- QED power counting (times 2, to stay in ℤ): with `L = I_γ + I_e − V + 1`,
`2V = E_e + 2I_e`, `V = E_γ + 2I_γ`: `2(4L − 2I_γ − I_e) = 8 − 2E_γ − 3E_e`. -/
theorem qed_degree (L Ig Ie V Eg Ee : ℤ) (hL : L = Ig + Ie - V + 1)
    (he : 2 * V = Ee + 2 * Ie) (hg : V = Eg + 2 * Ig) :
    2 * (4 * L - 2 * Ig - Ie) = 8 - 2 * Eg - 3 * Ee := by
  subst hL; linarith

/-- Subtraction kernel. -/
theorem subtraction_kernel (k p μ : ℝ) (hp : 0 < k + p) (hμ : 0 < k + μ) :
    1 / (k + p) - 1 / (k + μ) = (μ - p) / ((k + p) * (k + μ)) := by
  field_simp; ring

/-! ## Electron g − 2 -/

noncomputable def alpha_bar : Bar := ⟨1 / 137.035999198, 1 / 137.035999156⟩
def ae_bar : Bar := pm 0.00115965218059 1.3e-13
axiom alpha : ℝ
axiom alpha_in : alpha_bar.mem alpha
axiom ae_meas : ℝ
axiom ae_in : ae_bar.mem ae_meas

def C2 : ℝ := -0.328478965579
def C3 : ℝ := 1.181241456587
def C4 : ℝ := -1.9113

noncomputable def ae1 (x : ℝ) : ℝ := x / 2
noncomputable def ae2 (x : ℝ) : ℝ := x / 2 + C2 * x ^ 2
noncomputable def ae3 (x : ℝ) : ℝ := x / 2 + C2 * x ^ 2 + C3 * x ^ 3
noncomputable def ae4 (x : ℝ) : ℝ := x / 2 + C2 * x ^ 2 + C3 * x ^ 3 + C4 * x ^ 4

lemma x_bounds : (0.0023228194638:ℝ) < alpha / Real.pi ∧ alpha / Real.pi < 0.0023228194646 := by
  obtain ⟨a1, a2⟩ := alpha_in
  simp only [alpha_bar] at a1 a2
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have hp := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp]
    have : (0.0023228194638:ℝ) * Real.pi < 0.0023228194638 * 3.14159265358979323847 := by
      nlinarith
    have h2 : (0.0023228194638:ℝ) * 3.14159265358979323847 < 1 / 137.035999198 := by norm_num
    linarith
  · rw [div_lt_iff₀ hp]
    have : (0.0023228194646:ℝ) * 3.14159265358979323846 < 0.0023228194646 * Real.pi := by
      nlinarith
    have h2 : (1 / 137.035999156 : ℝ) < 0.0023228194646 * 3.14159265358979323846 := by norm_num
    linarith

lemma pow_bounds (x : ℝ) (h1 : (0.0023228194638:ℝ) < x) (h2 : x < 0.0023228194646) :
    (0.0023228194638:ℝ) ^ 2 < x ^ 2 ∧ x ^ 2 < (0.0023228194646:ℝ) ^ 2 ∧
    (0.0023228194638:ℝ) ^ 3 < x ^ 3 ∧ x ^ 3 < (0.0023228194646:ℝ) ^ 3 ∧
    (0.0023228194638:ℝ) ^ 4 < x ^ 4 ∧ x ^ 4 < (0.0023228194646:ℝ) ^ 4 := by
  have h0 : (0:ℝ) ≤ 0.0023228194638 := by norm_num
  refine ⟨pow_lt_pow_left₀ h1 h0 (by norm_num), pow_lt_pow_left₀ h2 (by linarith) (by norm_num),
    pow_lt_pow_left₀ h1 h0 (by norm_num), pow_lt_pow_left₀ h2 (by linarith) (by norm_num),
    pow_lt_pow_left₀ h1 h0 (by norm_num), pow_lt_pow_left₀ h2 (by linarith) (by norm_num)⟩

theorem one_loop_excluded : 1e-6 < ae1 (alpha / Real.pi) - ae_meas := by
  obtain ⟨h1, h2⟩ := x_bounds
  have := ae_in.2; simp only [ae_bar, pm] at this
  unfold ae1; linarith

theorem two_loop_excluded : 1e-10 < ae_meas - ae2 (alpha / Real.pi) := by
  obtain ⟨h1, h2⟩ := x_bounds
  obtain ⟨q1, q2, -, -, -, -⟩ := pow_bounds _ h1 h2
  have := ae_in.1; simp only [ae_bar, pm] at this
  unfold ae2 C2; linarith

theorem three_loop_within : |ae3 (alpha / Real.pi) - ae_meas| < 1e-10 := by
  obtain ⟨h1, h2⟩ := x_bounds
  obtain ⟨q1, q2, c1, c2, -, -⟩ := pow_bounds _ h1 h2
  obtain ⟨m1, m2⟩ := ae_in; simp only [ae_bar, pm] at m1 m2
  unfold ae3 C2 C3
  rw [abs_lt]; constructor <;> linarith

theorem four_loop_within : |ae4 (alpha / Real.pi) - ae_meas| < 1e-11 := by
  obtain ⟨h1, h2⟩ := x_bounds
  obtain ⟨q1, q2, c1, c2, f1, f2⟩ := pow_bounds _ h1 h2
  obtain ⟨m1, m2⟩ := ae_in; simp only [ae_bar, pm] at m1 m2
  unfold ae4 C2 C3 C4
  rw [abs_lt]; constructor <;> linarith

end WikiPhysics.BogoliubovParasyuk
