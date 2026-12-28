import WikiPhysics.Basic

/-!
# The impedance of free space (עכבת הריק)

* `wave`: from `E = μ c H` and `H = ε c E` (nonzero wave) follow `μ ε c² = 1` and `E² ε = H² μ`;
* `sheet`: the amplitudes `t = 2R/(2R + Z)`, `r = −Z/(2R + Z)` satisfy the two boundary conditions;
  `absorbed`: `1 − t² − r² = 4RZ/(2R + Z)²`; `half`: this is at most ½;
* `sunlight`, `glass`: worked numbers.

Data (axioms, published errors): `Z0`, CODATA 2022, 376.730313412(59) Ω; `opacity`, single-layer graphene, 0.023 ± 0.001
(arXiv:0803.3718, optical accuracy ± 0.1 %).
`z0_within_error_bar`: `2 h α/e²` with the central CODATA value of α (a consistency check: the two are not independent);
`old_value_within_error_bar`: `4π·10⁻⁷ c` still lies in the bar; `rough_value_outside_error_bar`: `120 π` does not;
`graphene_within_error_bar`: `1 − (1 + πα/2)⁻²` lies in the graphene bar.

Not checked: the universal conductivity e²/4ħ of graphene, formulas for cables and antennas.
-/

namespace WikiPhysics.ImpedanceOfFreeSpace

noncomputable section

open Real

theorem wave (E H μ ε v : ℝ) (hE : E ≠ 0) (h1 : E = μ * v * H) (h2 : H = ε * v * E) :
    μ * ε * v ^ 2 = 1 ∧ E ^ 2 * ε = H ^ 2 * μ := by
  have k : E * (μ * ε * v ^ 2) = E * 1 := by
    calc E * (μ * ε * v ^ 2) = μ * v * (ε * v * E) := by ring
      _ = μ * v * H := by rw [← h2]
      _ = E * 1 := by rw [← h1, mul_one]
  have k1 := mul_left_cancel₀ hE k
  refine ⟨k1, ?_⟩
  calc E ^ 2 * ε = E ^ 2 * ε * (μ * ε * v ^ 2) := by rw [k1, mul_one]
    _ = (ε * v * E) ^ 2 * μ := by ring
    _ = H ^ 2 * μ := by rw [← h2]

theorem sheet (R Z : ℝ) (hR : 0 < R) (hZ : 0 < Z) :
    1 + -(Z / (2 * R + Z)) = 2 * R / (2 * R + Z) ∧
    (1 - -(Z / (2 * R + Z))) / Z - 2 * R / (2 * R + Z) / Z = 2 * R / (2 * R + Z) / R := by
  have h : 2 * R + Z ≠ 0 := by positivity
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem absorbed (R Z : ℝ) (hR : 0 < R) (hZ : 0 < Z) :
    1 - (2 * R / (2 * R + Z)) ^ 2 - (Z / (2 * R + Z)) ^ 2 = 4 * R * Z / (2 * R + Z) ^ 2 := by
  have h : 2 * R + Z ≠ 0 := by positivity
  field_simp
  ring

theorem half (R Z : ℝ) (hR : 0 < R) (hZ : 0 < Z) : 4 * R * Z / (2 * R + Z) ^ 2 ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * R - Z)]

theorem sunlight : (1012 : ℝ) ^ 2 < 2 * 1361 * 376.7303 ∧ (2 * 1361 * 376.7303 : ℝ) < 1013 ^ 2 := by
  constructor <;> norm_num

theorem glass : (((1 - 1.5) / (1 + 1.5)) ^ 2 : ℝ) = 0.04 := by norm_num

/-! ## CODATA -/

axiom Z0 : ℝ
axiom Z0_bar : (pm 376.730313412 0.000000059).mem Z0

/-- central value of 1/α, CODATA 2022 -/
def invAlpha : ℝ := 137.035999177

theorem z0_within_error_bar : (pm 376.730313412 0.000000059).mem (2 * h / (e ^ 2 * invAlpha)) := by
  unfold h e invAlpha
  constructor
  · show (376.730313412 : ℝ) - 0.000000059 ≤ _
    norm_num
  · show _ ≤ (376.730313412 : ℝ) + 0.000000059
    norm_num

theorem old_value_within_error_bar : (pm 376.730313412 0.000000059).mem (4 * π * 1e-7 * c) := by
  have a := Real.pi_gt_d20
  have b := Real.pi_lt_d20
  unfold c
  constructor
  · show (376.730313412 : ℝ) - 0.000000059 ≤ _
    norm_num
    linarith
  · show _ ≤ (376.730313412 : ℝ) + 0.000000059
    norm_num
    linarith

theorem rough_value_outside_error_bar : Z0 < 120 * π := by
  have a := Real.pi_gt_d4
  have b : Z0 ≤ (376.730313412 : ℝ) + 0.000000059 := Z0_bar.2
  norm_num at b
  linarith

/-! ## Graphene -/

axiom opacity : ℝ
axiom opacity_bar : (pm 0.023 0.001).mem opacity

theorem graphene_within_error_bar : (pm 0.023 0.001).mem (1 - 1 / (1 + π / (2 * invAlpha)) ^ 2) := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  have x1 : (0.0114 : ℝ) < π / (2 * invAlpha) := by
    unfold invAlpha; rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  have x2 : π / (2 * invAlpha) < (0.0115 : ℝ) := by
    unfold invAlpha; rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith
  set x := π / (2 * invAlpha) with hx
  have p : (0 : ℝ) < (1 + x) ^ 2 := by positivity
  have l : (1.0229 : ℝ) < (1 + x) ^ 2 := by nlinarith
  have u : (1 + x) ^ 2 < (1.0232 : ℝ) := by nlinarith
  constructor
  · show (0.023 : ℝ) - 0.001 ≤ 1 - 1 / (1 + x) ^ 2
    have : 1 / (1 + x) ^ 2 ≤ (0.978 : ℝ) := by
      rw [div_le_iff₀ p]; linarith
    linarith
  · show 1 - 1 / (1 + x) ^ 2 ≤ (0.023 : ℝ) + 0.001
    have : (0.976 : ℝ) ≤ 1 / (1 + x) ^ 2 := by
      rw [le_div_iff₀ p]; linarith
    linarith

end

end WikiPhysics.ImpedanceOfFreeSpace
