import WikiPhysics.Basic

/-!
# jj coupling (צימוד jj)

What is checked here:
* `state_count_equivalent`: for two equivalent p electrons (np²), `C(6,2) = 15`; the LS terms
  ¹S + ³P + ¹D give 1 + 9 + 5 = 15 states and the jj groups (½,½), (½,³⁄₂), (³⁄₂,³⁄₂)
  give 1 + 8 + 6 = 15.
* `state_count_nonequivalent`: for np n′p, 6 · 6 = 36; LS: 1+3+5+3+9+15 = 36; jj: 4+8+8+16 = 36.
* `jj_limit_J0`, `jj_limit_J2`: in the spin–orbit matrices of p² (Condon–Shortley phases)
  with no electrostatic term, the J = 0 block [[−ζ, −√2ζ], [−√2ζ, 0]] has eigenvalues ζ and −2ζ,
  and the J = 2 block [[ζ/2, ζ/√2], [ζ/√2, 0]] has eigenvalues ζ and −ζ/2: exactly the jj
  energies −2ζ, −ζ/2, +ζ (sums of one-electron energies −ζ for j = ½ and +ζ/2 for j = ³⁄₂).
* `lande_intervals`: the first-order LS splittings of ³P_J, −ζ, −ζ/2, +ζ/2, have interval ratio 2.
* `pb_J1_model`, `pb_J0_sign_change`: arithmetic of the intermediate-coupling model with the
  parameters fitted in the article (E₀ = 16078.1, F₂ = 914.6, ζ = 7337.8 cm⁻¹): the J = 1 level
  is at 7836.2 cm⁻¹, and the lower J = 0 eigenvalue lies between −16170 and −16160 relative to
  E₀ (the characteristic polynomial changes sign), i.e. about −87 cm⁻¹. The fit itself (least
  squares) is not checked.
* Experimental axioms: the Pb I 6p² levels ³P₁ = 7819.263 and ³P₂ = 10650.327 cm⁻¹ above ³P₀
  (NIST values quoted from memory; the bars ± 0.01 cm⁻¹ are ours).
  `lande_outside_error_bar`: the measured interval ratio is below 0.37, so the LS interval
  rule (ratio 2) is excluded; `pure_jj_outside_error_bar`: the two levels differ by more than
  2800 cm⁻¹, so the pure-jj degeneracy of the (½,³⁄₂) pair is also excluded.
-/

namespace WikiPhysics.JJCoupling

open WikiPhysics

theorem state_count_equivalent :
    Nat.choose 6 2 = 15 ∧ 1 + 9 + 5 = 15 ∧ 1 + 8 + 6 = 15 := by
  refine ⟨by decide, by norm_num, by norm_num⟩

theorem state_count_nonequivalent :
    6 * 6 = 36 ∧ 1 + 3 + 5 + 3 + 9 + 15 = 36 ∧ 4 + 8 + 8 + 16 = 36 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem jj_limit_J0 (z : ℝ) :
    (-z - z) * (0 - z) - (Real.sqrt 2 * z) ^ 2 = 0 ∧
      (-z - (-2 * z)) * (0 - (-2 * z)) - (Real.sqrt 2 * z) ^ 2 = 0 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e1 : (Real.sqrt 2 * z) ^ 2 = 2 * z ^ 2 := by rw [mul_pow, hs]
  rw [e1]; constructor <;> ring

theorem jj_limit_J2 (z : ℝ) :
    (z / 2 - z) * (0 - z) - (z / Real.sqrt 2) ^ 2 = 0 ∧
      (z / 2 - (-z / 2)) * (0 - (-z / 2)) - (z / Real.sqrt 2) ^ 2 = 0 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e1 : (z / Real.sqrt 2) ^ 2 = z ^ 2 / 2 := by rw [div_pow, hs]
  rw [e1]; constructor <;> ring

theorem lande_intervals (z : ℝ) (hz : z ≠ 0) :
    ((z / 2) - (-z / 2)) / ((-z / 2) - (-z)) = 2 := by
  have : (-z / 2) - (-z) = z / 2 := by ring
  rw [this]
  have h2 : (z / 2) - (-z / 2) = 2 * (z / 2) := by ring
  rw [h2]
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  rw [mul_div_assoc, div_self hz2, mul_one]

def E0 : ℝ := 16078.1
def F2 : ℝ := 914.6
def zeta : ℝ := 7337.8

theorem pb_J1_model : E0 - 5 * F2 - zeta / 2 = 7836.2 := by
  unfold E0 F2 zeta; norm_num

/-- Characteristic polynomial of the J = 0 block (relative to E₀). -/
def p0 (x : ℝ) : ℝ := (-5 * F2 - zeta - x) * (10 * F2 - x) - 2 * zeta ^ 2

theorem pb_J0_sign_change : 0 < p0 (-16170) ∧ p0 (-16160) < 0 := by
  unfold p0 F2 zeta; constructor <;> norm_num

/-- Pb I levels above ³P₀ (cm⁻¹); bars ours. -/
def P1Bar : Bar := pm 7819.263 0.01
def P2Bar : Bar := pm 10650.327 0.01
axiom P1 : ℝ
axiom P2 : ℝ
axiom P1_bar : P1Bar.mem P1
axiom P2_bar : P2Bar.mem P2

theorem lande_outside_error_bar : (P2 - P1) < 0.37 * P1 ∧ P2 - P1 ≠ 2 * P1 := by
  have h1 : (7819.263 - 0.01 : ℝ) ≤ P1 ∧ P1 ≤ 7819.263 + 0.01 := P1_bar
  have h2 : (10650.327 - 0.01 : ℝ) ≤ P2 ∧ P2 ≤ 10650.327 + 0.01 := P2_bar
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  norm_num at a1 b1 a2 b2
  constructor
  · linarith
  · intro h; linarith

theorem pure_jj_outside_error_bar : 2800 < P2 - P1 := by
  have h1 : (7819.263 - 0.01 : ℝ) ≤ P1 ∧ P1 ≤ 7819.263 + 0.01 := P1_bar
  have h2 : (10650.327 - 0.01 : ℝ) ≤ P2 ∧ P2 ≤ 10650.327 + 0.01 := P2_bar
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  norm_num at a1 b1 a2 b2
  linarith

end WikiPhysics.JJCoupling
