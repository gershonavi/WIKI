import WikiPhysics.Basic

/-!
# Wigner D-matrix (מטריצת D של ויגנר)

Exact statements, with c = cos(β/2), s = sin(β/2):
* `K_square`: `(-iσ_y)² = -1`; `compose`: d^{1/2}(a) d^{1/2}(b) = d^{1/2}(a+b) (first column);
* `full_turn`, `double_turn`: the spin 1/2 factor is -1 after 2π and 1 after 4π;
* `spin1_first_column`: c² = (1+cos β)/2, s² = (1-cos β)/2, 2cs = sin β; `spin1_norm`: probabilities add up to 1;
* `sixty`: binomial probabilities for β = 60°, and the mean value 1 = 2 cos 60° for spin 2;
* `dimuon`: ((1+x)/2)² + ((1-x)/2)² = (1+x²)/2; `orthogonality`: ∫x² = 2/3.

Experiment (axiom): period of the neutron interference pattern under spin rotation, 704 ± 38 degrees (Rauch et al. 1975):
value and bar quoted from memory; the paper was not opened.
* `period_within_error_bar`: 720 lies inside; `period_outside_error_bar`: 360 is excluded.
-/

namespace WikiPhysics.WignerDMatrix

noncomputable section

open Real

theorem K_square : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, -1; 1, 0] = !![-1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem compose (a b : ℝ) : cos a * cos b - sin a * sin b = cos (a + b) ∧ sin a * cos b + cos a * sin b = sin (a + b) :=
  ⟨(Real.cos_add a b).symm, (Real.sin_add a b).symm⟩

theorem full_turn : cos (2 * π / 2) = -1 := by
  have : 2 * π / 2 = π := by ring
  rw [this]; exact Real.cos_pi

theorem double_turn : cos (4 * π / 2) = 1 := by
  have : 4 * π / 2 = 2 * π := by ring
  rw [this]; exact Real.cos_two_pi

theorem spin1_first_column (x : ℝ) : cos x ^ 2 = (1 + cos (2 * x)) / 2 ∧ sin x ^ 2 = (1 - cos (2 * x)) / 2 ∧
    2 * cos x * sin x = sin (2 * x) := by
  have h := Real.sin_sq_add_cos_sq x
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.cos_two_mul]; ring
  · rw [Real.cos_two_mul]; linarith
  · rw [Real.sin_two_mul]; ring

theorem spin1_norm (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (c ^ 2) ^ 2 + 2 * (c * s) ^ 2 + (s ^ 2) ^ 2 = 1 := by
  have : (c ^ 2) ^ 2 + 2 * (c * s) ^ 2 + (s ^ 2) ^ 2 = (c ^ 2 + s ^ 2) ^ 2 := by ring
  rw [this, h]; norm_num

theorem sixty : ((3 : ℝ) / 4) ^ 2 = 9 / 16 ∧ 2 * ((3 : ℝ) / 4) * (1 / 4) = 6 / 16 ∧ ((1 : ℝ) / 4) ^ 2 = 1 / 16 ∧
    (4 : ℝ) * (3 / 4) ^ 3 * (1 / 4) = 108 / 256 ∧ (6 : ℝ) * (3 / 4) ^ 2 * (1 / 4) ^ 2 = 54 / 256 ∧
    ((2 : ℝ) * 81 + 108 - 12 - 2) / 256 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem dimuon (x : ℝ) : ((1 + x) / 2) ^ 2 + ((1 - x) / 2) ^ 2 = (1 + x ^ 2) / 2 := by ring

theorem orthogonality : ∫ x in (-1 : ℝ)..1, x ^ 2 = 2 / 3 := by
  rw [integral_pow]; norm_num

/-! ## Neutron interferometer -/

axiom period : ℝ
axiom period_bar : (pm 704 38).mem period

theorem period_within_error_bar : |(720 : ℝ) - period| ≤ 54 ∧ (pm 704 38).mem 720 := by
  have a1 : (704 - 38 : ℝ) ≤ period := period_bar.1
  have a2 : period ≤ (704 + 38 : ℝ) := period_bar.2
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · show (704 - 38 : ℝ) ≤ 720
    norm_num
  · show (720 : ℝ) ≤ 704 + 38
    norm_num

theorem period_outside_error_bar : (360 : ℝ) + 300 < period := by
  have a1 : (704 - 38 : ℝ) ≤ period := period_bar.1
  linarith

end

end WikiPhysics.WignerDMatrix
