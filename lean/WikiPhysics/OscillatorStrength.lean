import WikiPhysics.Basic

/-!
# Oscillator strength (חוזק מתנד)

Exact statements: `harmonic` (f = 1), `box` (f₁ₙ from the energies and matrix elements), `sum_rule_two` (step 4→5 of the
Thomas–Reiche–Kuhn derivation for a finite sum), `excited` (2 − 1 = 1), `lyman` (2¹³/3⁹ from the general formula).
Numbers: `∫σ dν` constant, the constant of the A–f relation, Lyman α, the interstellar example.

Experiment (axioms): lifetimes of Na 3p ²P₁/₂ and ²P₃/₂, `16.299 ± 0.021` ns and `16.254 ± 0.022` ns (Volz et al., PRL 76, 2862,
1996; published errors; wavelengths 589.756 and 589.158 nm are handbook values).
* `lifetime_ratio_within_error_bar`: equal radial matrix elements give `τ₁ = τ₂ (λ₁/λ₂)³`; the difference from the measured
  τ₁ is below 0.05 ns, which is about the sum of the two bars (adding the bars is our choice);
* `na_strengths`, `na_sum`: f values 0.32 and 0.64, and their sum is below 1.

Not checked: the classical absorption integral, the hydrogen matrix elements for n > 2, the hydrogen continuum,
the effective-mass statement.
-/

namespace WikiPhysics.OscillatorStrength

noncomputable section

open Real

theorem harmonic (m w hb : ℝ) (hm : m ≠ 0) (hw : w ≠ 0) (hh : hb ≠ 0) :
    2 * m * w / hb * (hb / (2 * m * w)) = 1 := by field_simp

theorem box (m L hb p n : ℝ) (hm : m ≠ 0) (hL : L ≠ 0) (hh : hb ≠ 0) (hp : p ≠ 0) (hn : n ^ 2 - 1 ≠ 0) :
    2 * m / hb ^ 2 * (hb ^ 2 * p ^ 2 * (n ^ 2 - 1) / (2 * m * L ^ 2)) * (8 * L / p ^ 2 * (n / (n ^ 2 - 1) ^ 2)) ^ 2
      = 64 / p ^ 2 * (n ^ 2 / (n ^ 2 - 1) ^ 3) := by
  field_simp
  try ring

theorem box_values : (0.96 : ℝ) < 256 / (27 * π ^ 2) ∧ 256 / (27 * π ^ 2) < (0.962 : ℝ) := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  have s1 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have s2 : π ^ 2 < (9.870 : ℝ) := by nlinarith
  have h : (0 : ℝ) < 27 * π ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ h]; linarith
  · rw [div_lt_iff₀ h]; linarith

/-- if `2m Σ ω |x|² = ħ` then `Σ (2mω/ħ)|x|² = 1` -/
theorem sum_rule_two {ι : Type*} (s : Finset ι) (w q : ι → ℝ) (m hb : ℝ) (hh : hb ≠ 0)
    (h : 2 * m * ∑ i ∈ s, w i * q i = hb) : ∑ i ∈ s, 2 * m * w i / hb * q i = 1 := by
  have : ∑ i ∈ s, 2 * m * w i / hb * q i = (2 * m * ∑ i ∈ s, w i * q i) / hb := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [this, h, div_self hh]

theorem excited : (2 : ℝ) + -1 = 1 := by norm_num

def fH (n : ℕ) : ℝ := 2 ^ 8 * (n : ℝ) ^ 5 * ((n : ℝ) - 1) ^ (2 * n - 4) / (3 * ((n : ℝ) + 1) ^ (2 * n + 4))

theorem lyman : fH 2 = 2 ^ 13 / 3 ^ 9 := by unfold fH; norm_num
theorem lyman_values : (0.4161 : ℝ) < fH 2 ∧ fH 2 < (0.4163 : ℝ) ∧ (0.0791 : ℝ) < fH 3 ∧ fH 3 < (0.0792 : ℝ) ∧
    (0.0289 : ℝ) < fH 4 ∧ fH 4 < (0.0291 : ℝ) := by
  unfold fH; norm_num

/-! ## Constants -/

/-- `e²/(4 ε₀ m c)`, m² Hz (ε₀ = 8.8541878e-12, m = 9.1093837e-31) -/
theorem area : (2.653e-6 : ℝ) < WikiPhysics.e ^ 2 / (4 * 8.8541878e-12 * 9.1093837e-31 * WikiPhysics.c) ∧
    WikiPhysics.e ^ 2 / (4 * 8.8541878e-12 * 9.1093837e-31 * WikiPhysics.c) < (2.655e-6 : ℝ) := by
  unfold WikiPhysics.e WikiPhysics.c; constructor <;> norm_num

/-- `2π e²/(ε₀ m c) = 8π · e²/(4 ε₀ m c)`, with 2.654e-6 from `area` -/
theorem aConst : (6.67e-5 : ℝ) < 8 * π * 2.654e-6 ∧ 8 * π * 2.654e-6 < (6.671e-5 : ℝ) := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  constructor <;> linarith

theorem lyman_life : (6.25e8 : ℝ) < 6.670e-5 / (1.2157e-7) ^ 2 * (1 / 3) * 0.4162 ∧
    6.670e-5 / (1.2157e-7) ^ 2 * (1 / 3) * 0.4162 < (6.27e8 : ℝ) := by norm_num

theorem cloud : (1.96e-12 : ℝ) < 8.85e-15 * (5.89e-7) ^ 2 * 0.640 * 1e15 ∧
    8.85e-15 * (5.89e-7) ^ 2 * 0.640 * 1e15 < (1.98e-12 : ℝ) := by norm_num

/-! ## Sodium -/

axiom tau1 : ℝ
axiom tau1_bar : (pm 16.299 0.021).mem tau1
axiom tau2 : ℝ
axiom tau2_bar : (pm 16.254 0.022).mem tau2

theorem lifetime_ratio_within_error_bar : |tau1 - tau2 * (589.756 / 589.158) ^ 3| < 0.05 := by
  have a1 : (16.299 : ℝ) - 0.021 ≤ tau1 := tau1_bar.1
  have a2 : tau1 ≤ (16.299 : ℝ) + 0.021 := tau1_bar.2
  have b1 : (16.254 : ℝ) - 0.022 ≤ tau2 := tau2_bar.1
  have b2 : tau2 ≤ (16.254 : ℝ) + 0.022 := tau2_bar.2
  have r1 : (1.003 : ℝ) < (589.756 / 589.158) ^ 3 := by norm_num
  have r2 : ((589.756 / 589.158) ^ 3 : ℝ) < (1.0031 : ℝ) := by norm_num
  rw [abs_lt]
  constructor <;> nlinarith

/-- `f = λ² (g₂/g₁)/(K τ)`, in units nm² and ns: `K = 6.670e-5 m²/s = 6.670e4 nm²/ns` -/
def fNa (lam g t : ℝ) : ℝ := lam ^ 2 * g / (6.670e4 * t)

theorem na_strengths : (0.319 : ℝ) < fNa 589.756 1 tau1 ∧ fNa 589.756 1 tau1 < (0.321 : ℝ) ∧
    (0.639 : ℝ) < fNa 589.158 2 tau2 ∧ fNa 589.158 2 tau2 < (0.642 : ℝ) := by
  have a1 : (16.299 : ℝ) - 0.021 ≤ tau1 := tau1_bar.1
  have a2 : tau1 ≤ (16.299 : ℝ) + 0.021 := tau1_bar.2
  have b1 : (16.254 : ℝ) - 0.022 ≤ tau2 := tau2_bar.1
  have b2 : tau2 ≤ (16.254 : ℝ) + 0.022 := tau2_bar.2
  have p1 : (0 : ℝ) < 6.670e4 * tau1 := by linarith
  have p2 : (0 : ℝ) < 6.670e4 * tau2 := by linarith
  unfold fNa
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ p1]; linarith
  · rw [div_lt_iff₀ p1]; linarith
  · rw [lt_div_iff₀ p2]; linarith
  · rw [div_lt_iff₀ p2]; linarith

theorem na_sum : fNa 589.756 1 tau1 + fNa 589.158 2 tau2 < 1 := by
  obtain ⟨_, h1, _, h2⟩ := na_strengths
  linarith

end

end WikiPhysics.OscillatorStrength
