import Mathlib

/-!
# Planck constant — קבוע פלאנק

h, e, c, k_B are exact SI constants (2019), hence ordinary definitions.

* `geometric_mean_number`: with r = e^{−x} the two series Σrⁿ = 1/(1−r), Σn rⁿ = r/(1−r)² (from Mathlib) give the mean number r/(1−r) of quanta.
* `kibble`: mg = BLI and V = BLv give mgv = VI; `kibble_quantum`: with Josephson voltages and the Hall resistance e cancels.
* `millikan_slope_within_error_bar`: h/e lies inside the PUBLISHED slope 4.128·10⁻¹⁵ V s ± 0.5 % (axiom, Millikan 1916, "about .5 per cent", which he quoted for
  his final h; applying it to the slope is OUR reading). `millikan_h_excluded`: his h itself, 6.57·10⁻³⁴ ± 0.5 %, does not contain the modern value.
* `silicon_within_error_bar`: 6.62607014(20)·10⁻³⁴ (2011) contains it. `nist2007_excluded`: 6.62606891(24)·10⁻³⁴ is five standard deviations away. PUBLISHED bars.
* `atom_does_not_collapse`: the lower bound of the hydrogen energy estimate.
* `hc_value`, `xray`, `led`, `kilogram_frequency`, `swing`: worked numbers.
-/

namespace WikiPhysics.PlanckConstantBasics

noncomputable section

def h : ℝ := 6.62607015e-34
def e : ℝ := 1.602176634e-19
def c : ℝ := 299792458

theorem geometric_mean_number (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : (∑' n : ℕ, (n : ℝ) * r ^ n) / (∑' n : ℕ, r ^ n) = r / (1 - r) := by
  have hn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h2 : (1 - r) ≠ 0 := by linarith
  rw [tsum_geometric_of_lt_one h0 h1, tsum_coe_mul_geometric_of_norm_lt_one hn]
  first | (field_simp; done) | (field_simp; ring)

theorem kibble (m g BL I V v : ℝ) (h1 : m * g = BL * I) (h2 : V = BL * v) : m * g * v = V * I := by rw [h1, h2]; ring

theorem kibble_quantum (H q n1 n2 i f1 f2 : ℝ) (hH : H ≠ 0) (hq : q ≠ 0) (hi : i ≠ 0) :
    (n1 * H * f1 / (2 * q)) * ((n2 * H * f2 / (2 * q)) / (H / (i * q ^ 2))) = n1 * n2 * i / 4 * H * f1 * f2 := by
  field_simp
  first | (norm_num; done) | (ring_nf; done) | (norm_num; ring)

axiom millikanSlope : ℝ
axiom millikanSlope_bar : |millikanSlope - 4.128e-15| ≤ 0.005 * 4.128e-15

theorem millikan_slope_within_error_bar : |h / e - 4.128e-15| ≤ 0.005 * 4.128e-15 := by
  unfold h e; rw [abs_le]; constructor <;> norm_num

axiom millikanH : ℝ
axiom millikanH_bar : |millikanH - 6.57e-34| ≤ 0.005 * 6.57e-34

theorem millikan_h_excluded : millikanH < h := by
  have k := abs_le.mp millikanH_bar
  have a : (6.57e-34 : ℝ) + 0.005 * 6.57e-34 < 6.62607015e-34 := by norm_num
  unfold h; linarith [k.2]

/-- measured values in units of 10⁻³⁴ J s -/
axiom silicon2011 : ℝ
axiom silicon2011_bar : |silicon2011 - 6.62607014| ≤ 0.00000020
axiom nist2007 : ℝ
axiom nist2007_bar : |nist2007 - 6.62606891| ≤ 0.00000024

theorem silicon_within_error_bar : |(6.62607015 : ℝ) - 6.62607014| ≤ 0.00000020 := by rw [abs_le]; constructor <;> norm_num

theorem nist2007_excluded : 4 * 0.00000024 < 6.62607015 - nist2007 := by
  have k := abs_le.mp nist2007_bar
  linarith [k.2]

/-- E(r) = A/r² − B/r (A = ħ²/2m, B = ke²) has the lower bound −B²/(4A), reached at r = 2A/B = ħ²/(m k e²) -/
theorem atom_does_not_collapse (A B r : ℝ) (hA : 0 < A) (hr : r ≠ 0) : -(B ^ 2 / (4 * A)) ≤ A / r ^ 2 - B / r := by
  have key : A / r ^ 2 - B / r + B ^ 2 / (4 * A) = A * (1 / r - B / (2 * A)) ^ 2 := by
    have hA' := ne_of_gt hA
    field_simp
    ring
  have h0 : 0 ≤ A * (1 / r - B / (2 * A)) ^ 2 := by positivity
  linarith

/-- h c/e in eV·nm -/
theorem hc_value : 1239.8 < h * c / e * 1e9 ∧ h * c / e * 1e9 < 1239.9 := by unfold h c e; constructor <;> norm_num

theorem xray : (0.0309 : ℝ) < 1239.84 / 40000 ∧ (1239.84 : ℝ) / 40000 < 0.0310 ∧ (2.25 : ℝ) < 1239.84 / 550 := by refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem led : 6.5e-34 < 1.9 * e * 650e-9 / c ∧ 1.9 * e * 650e-9 / c < 6.7e-34 := by unfold e c; constructor <;> norm_num

theorem kilogram_frequency : 1.35e50 < c ^ 2 / h ∧ c ^ 2 / h < 1.36e50 := by unfold c h; constructor <;> norm_num

theorem swing : 1.5e33 < 1 / h ∧ 1 / h < 1.51e33 := by unfold h; constructor <;> norm_num

end

end WikiPhysics.PlanckConstantBasics
