import WikiPhysics.Basic

/-!
# Deep inelastic scattering (פיזור לא אלסטי עמוק)

**Experimental axiom:** the Gross–Llewellyn Smith integral `∫F₃dx = 2.50 ± 0.018 (stat) ± 0.078 (syst)` at `Q² = 3 GeV²`
(CCFR, quoted in hep-ex/9506010). The two published errors are added in quadrature here to `0.080`.
* `three_quarks_within_error_bar`: `3(1 − a − 3.583 a²) − 0.27/Q²` with `a = 0.32/π` lies inside. The coupling `0.32` is an
  input known to a few per cent (not from this measurement), and the last term is the published higher-twist estimate;
* `free_quarks_excluded`: the uncorrected value 3 is outside; `two_excluded`, `four_excluded`: with the same corrections, two
  or four valence quarks are outside.

Derivations: `x_is_momentum_fraction`, `hadron_mass`, `quadrature`, `charge_average`.
Numbers: the kinematic example (`sin² 5° = 0.0075961` is an input) and the elastic form factor.

Not checked: the cross-section formula, the Callan–Gross relation, DGLAP evolution, the momentum sum, and the figure.
-/

namespace WikiPhysics.DeepInelasticScattering

open WikiPhysics

noncomputable section

axiom gls : ℝ
axiom gls_measured : (pm 2.50 0.080).mem gls

theorem quadrature : (0.0800 : ℝ) ^ 2 < 0.018 ^ 2 + 0.078 ^ 2 ∧ (0.018 : ℝ) ^ 2 + 0.078 ^ 2 < 0.0801 ^ 2 := by
  constructor <;> norm_num

def a : ℝ := 0.32 / Real.pi

/-- `n` valence quarks with second-order QCD correction and higher-twist term at `Q² = 3` -/
def S (n : ℝ) : ℝ := n * (1 - a - 3.583 * a ^ 2) - 0.27 / 3

lemma a_bounds : (0.10185 : ℝ) < a ∧ a < (0.10187 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  unfold a
  constructor
  · rw [lt_div_iff₀ p0]; linarith
  · rw [div_lt_iff₀ p0]; linarith

lemma factor : (0.860 : ℝ) < 1 - a - 3.583 * a ^ 2 ∧ 1 - a - 3.583 * a ^ 2 < (0.862 : ℝ) := by
  obtain ⟨h1, h2⟩ := a_bounds
  constructor <;> nlinarith

theorem three_quarks_within_error_bar : (pm 2.50 0.080).mem (S 3) := by
  obtain ⟨h1, h2⟩ := factor
  constructor
  · show (2.50 : ℝ) - 0.080 ≤ S 3
    unfold S; linarith
  · show S 3 ≤ (2.50 : ℝ) + 0.080
    unfold S; linarith

theorem free_quarks_excluded : gls < 3 := by
  have h : gls ≤ (2.50 : ℝ) + 0.080 := gls_measured.2
  linarith

theorem two_excluded : S 2 < gls := by
  have h : (2.50 : ℝ) - 0.080 ≤ gls := gls_measured.1
  obtain ⟨h1, h2⟩ := factor
  unfold S; linarith

theorem four_excluded : gls < S 4 := by
  have h : gls ≤ (2.50 : ℝ) + 0.080 := gls_measured.2
  obtain ⟨h1, h2⟩ := factor
  unfold S; linarith

/-- massless struck quark stays massless: `2 ξ M ν − Q² = 0` -/
theorem x_is_momentum_fraction (xi M nu Q2 : ℝ) (hM : M ≠ 0) (hn : nu ≠ 0) (h : 2 * xi * M * nu - Q2 = 0) :
    xi = Q2 / (2 * M * nu) := by
  have hd : 2 * M * nu ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hM) hn
  rw [eq_div_iff hd]
  linarith

/-- with `Q² = |q|² − ν²` -/
theorem hadron_mass (M nu q2 Q2 : ℝ) (h : Q2 = q2 - nu ^ 2) : (M + nu) ^ 2 - q2 = M ^ 2 + 2 * M * nu - Q2 := by
  rw [h]; ring

theorem charge_average : ((2 / 3 : ℚ) ^ 2 + (1 / 3) ^ 2) / 2 = 5 / 18 ∧ (1 : ℚ) / ((1 ^ 2 + 0 ^ 2) / 2) = 2 := by
  constructor <;> norm_num

def Q2ex : ℝ := 4 * 10 * 6 * 0.0075961

theorem example_kinematics : (1.82 : ℝ) < Q2ex ∧ Q2ex < (1.83 : ℝ) ∧
    (0.242 : ℝ) < Q2ex / (2 * 0.93827 * 4) ∧ Q2ex / (2 * 0.93827 * 4) < (0.244 : ℝ) ∧
    (2.55 : ℝ) ^ 2 < 0.93827 ^ 2 + 2 * 0.93827 * 4 - Q2ex ∧ 0.93827 ^ 2 + 2 * 0.93827 * 4 - Q2ex < (2.57 : ℝ) ^ 2 := by
  unfold Q2ex
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem elastic_energy : (8.6 : ℝ) < 10 / (1 + 2 * 10 / 0.93827 * 0.0075961) ∧
    10 / (1 + 2 * 10 / 0.93827 * 0.0075961) < (8.61 : ℝ) := by constructor <;> norm_num

theorem elastic_suppression : (0.006 : ℝ) < (1 / (1 + 1.823 / 0.71) ^ 2) ^ 2 ∧
    (1 / (1 + 1.823 / 0.71) ^ 2) ^ 2 < (0.0063 : ℝ) := by constructor <;> norm_num

end

end WikiPhysics.DeepInelasticScattering
