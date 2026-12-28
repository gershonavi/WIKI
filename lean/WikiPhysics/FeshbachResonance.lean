import WikiPhysics.Basic

/-!
# Feshbach resonance (תהודת פשבך)

`a(B) = a_bg (1 − Δ/(B − B₀))`. Derived: the zero at `B₀ + Δ`, the sign on both sides, the bound state condition `κ = 1/a`
(the straight line `1 − κ r` vanishes at `a`), the unitary limit `σ ≤ 4π/k²`.

Lithium-6 parameters (definitions, published fit near the pole quoted from memory): B₀ = 832.18 G, Δ = −262.3 G,
a_bg = −1582 a₀; mass 9.98834e-27 kg.

Experiment (axioms): binding energies E_b/h in kHz (Zürn et al., PRL 110, 135301, 2013, table I):
* `e811` at 811.139 G: 1.803 ± 0.008 (stat) ± 0.017 (sys); * `e721` at 720.965 G: 127.115 ± 0.014 ± 0.017.
The bars used are the linear sums (our choice).
* `universal_within_error_bar`: `ħ/(2π m a²)` lies inside the bar at 811 G;
* `universal_outside_error_bar`: at 721 G it does not (the range of the force matters).

Not checked: the two-channel derivation, many-body numbers (0.38, 0.17), three-body losses.
-/

namespace WikiPhysics.FeshbachResonance

noncomputable section

open Real

def a (abg Δ B₀ B : ℝ) : ℝ := abg * (1 - Δ / (B - B₀))

theorem zero_crossing (abg Δ B₀ : ℝ) (h : Δ ≠ 0) : a abg Δ B₀ (B₀ + Δ) = 0 := by
  unfold a
  rw [show B₀ + Δ - B₀ = Δ by ring, div_self h]; ring

theorem line_zero (κ a : ℝ) (ha : a ≠ 0) (h : 1 - κ * a = 0) : κ = 1 / a := by
  rw [eq_div_iff ha]; linarith

theorem unitary (a k : ℝ) (hk : 0 < k) : 4 * π * a ^ 2 / (1 + k ^ 2 * a ^ 2) ≤ 4 * π / k ^ 2 := by
  have h1 : (0 : ℝ) < 1 + k ^ 2 * a ^ 2 := by positivity
  have h2 : (0 : ℝ) < k ^ 2 := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have := Real.pi_pos
  nlinarith

/-- lithium-6, in units of a₀ -/
def aLi (B : ℝ) : ℝ := a (-1582) (-262.3) 832.18 B

theorem aLi_811 : (18130 : ℝ) < aLi 811.139 ∧ aLi 811.139 < (18145 : ℝ) := by
  unfold aLi a; constructor <;> norm_num
theorem aLi_900 : (-7710 : ℝ) < aLi 900 ∧ aLi 900 < (-7690 : ℝ) := by
  unfold aLi a; constructor <;> norm_num
theorem aLi_721 : (2149 : ℝ) < aLi 720.965 ∧ aLi 720.965 < (2150 : ℝ) := by
  unfold aLi a; constructor <;> norm_num

/-- `E_b/h = h/(4π² m a²)` in kHz, `x = a/a₀` -/
def eb (x : ℝ) : ℝ := WikiPhysics.h / (4 * π ^ 2 * 9.98834e-27 * (x * 5.291772e-11) ^ 2) / 1000

/-- numerator constant: `eb x = K/(π² x²)` with K about 5.9225e9 -/
lemma eb_eq (x : ℝ) (hx : x ≠ 0) :
    eb x = WikiPhysics.h / (4 * 9.98834e-27 * 5.291772e-11 ^ 2 * 1000) / (π ^ 2 * x ^ 2) := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  unfold eb
  field_simp

lemma K_bounds : (5.92e9 : ℝ) < WikiPhysics.h / (4 * 9.98834e-27 * 5.291772e-11 ^ 2 * 1000) ∧
    WikiPhysics.h / (4 * 9.98834e-27 * 5.291772e-11 ^ 2 * 1000) < (5.924e9 : ℝ) := by
  unfold WikiPhysics.h; constructor <;> norm_num

lemma pi_sq : (9.869 : ℝ) < π ^ 2 ∧ π ^ 2 < (9.870 : ℝ) := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  constructor <;> nlinarith

axiom e811 : ℝ
axiom e811_bar : (pm 1.803 0.025).mem e811
axiom e721 : ℝ
axiom e721_bar : (pm 127.115 0.031).mem e721

theorem universal_within_error_bar : (pm 1.803 0.025).mem (eb (aLi 811.139)) := by
  obtain ⟨a1, a2⟩ := aLi_811
  obtain ⟨k1, k2⟩ := K_bounds
  obtain ⟨p1, p2⟩ := pi_sq
  have hx : (0 : ℝ) < aLi 811.139 := by linarith
  have x1 : (18130 : ℝ) ^ 2 < aLi 811.139 ^ 2 := by gcongr
  have x2 : aLi 811.139 ^ 2 < (18145 : ℝ) ^ 2 := by gcongr
  have d : (0 : ℝ) < π ^ 2 * aLi 811.139 ^ 2 := by positivity
  have d1 : (9.869 : ℝ) * 18130 ^ 2 < π ^ 2 * aLi 811.139 ^ 2 := by gcongr
  have d2 : π ^ 2 * aLi 811.139 ^ 2 < (9.870 : ℝ) * 18145 ^ 2 := by gcongr
  rw [eb_eq _ hx.ne']
  constructor
  · show (1.803 : ℝ) - 0.025 ≤ _
    rw [le_div_iff₀ d]
    have : ((1.803 : ℝ) - 0.025) * (9.870 * 18145 ^ 2) < 5.92e9 := by norm_num
    nlinarith
  · show _ ≤ (1.803 : ℝ) + 0.025
    rw [div_le_iff₀ d]
    have : (5.924e9 : ℝ) < (1.803 + 0.025) * (9.869 * 18130 ^ 2) := by norm_num
    nlinarith

theorem universal_outside_error_bar : e721 < eb (aLi 720.965) := by
  obtain ⟨a1, a2⟩ := aLi_721
  obtain ⟨k1, k2⟩ := K_bounds
  obtain ⟨p1, p2⟩ := pi_sq
  have b : e721 ≤ (127.115 : ℝ) + 0.031 := e721_bar.2
  have hx : (0 : ℝ) < aLi 720.965 := by linarith
  have x2 : aLi 720.965 ^ 2 < (2150 : ℝ) ^ 2 := by gcongr
  have d : (0 : ℝ) < π ^ 2 * aLi 720.965 ^ 2 := by positivity
  have d2 : π ^ 2 * aLi 720.965 ^ 2 < (9.870 : ℝ) * 2150 ^ 2 := by gcongr
  have key : (128 : ℝ) < eb (aLi 720.965) := by
    rw [eb_eq _ hx.ne', lt_div_iff₀ d]
    have : (128 : ℝ) * (9.870 * 2150 ^ 2) < 5.92e9 := by norm_num
    nlinarith
  linarith

end

end WikiPhysics.FeshbachResonance
