import WikiPhysics.Basic

/-!
# Bouncing ball (כדור קופץ)

**Regulation input (not a measurement):** the ITF rule for type-2 tennis balls,
dropped from 254 cm, rebound to between 135 and 147 cm. It is written as an
axiom with a bar, because it is the specification that balls are tested
against; there is no measured quantity here that a theory predicts.

Checks:
* `itf_cor_bar`: any rebound inside the ITF range gives `e = √(h'/h)` between
  0.729 and 0.761 (stated as `0.729² ≤ h'/254 ≤ 0.761²`): propagation only;
* exact: the total bouncing time `t₀(1 + 2e/(1 − e)) = t₀(1 + e)/(1 − e)` and the
  total distance `h₀(1 + 2e²/(1 − e²)) = h₀(1 + e²)/(1 − e²)`; for `e = 3/4`, the
  factors 7 and 25/7;
* the finite geometric sums `Σ_{n<N} eⁿ (1 − e) = 1 − e^N` behind them;
* glide-to-roll: `v' = v/(1 + I/(m r²))`, giving 5/7 (solid sphere) and 3/5
  (thin shell);
* stacked balls: the elastic result `((m − M)(−v) + 2Mv)/(M + m) = (3M − m)v/(M + m)`,
  tending to 3 (height ×9) as `m → 0`; for 0.058 kg on 0.62 kg, the height
  ratio is between 7.06 and 7.07.
-/

namespace WikiPhysics.BouncingBall

open WikiPhysics

def itf_bar : Bar := ⟨135, 147⟩
axiom hRebound : ℝ
axiom hRebound_in : itf_bar.mem hRebound

theorem itf_cor_bar : (0.729:ℝ) ^ 2 ≤ hRebound / 254 ∧ hRebound / 254 ≤ (0.761:ℝ) ^ 2 := by
  obtain ⟨a, b⟩ := hRebound_in
  simp only [itf_bar] at *
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem total_time (t0 e : ℝ) (he : e ≠ 1) :
    t0 * (1 + 2 * e / (1 - e)) = t0 * (1 + e) / (1 - e) := by
  have h : 1 - e ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  field_simp
  ring

theorem total_distance (h0 e : ℝ) (he : e ^ 2 ≠ 1) :
    h0 * (1 + 2 * e ^ 2 / (1 - e ^ 2)) = h0 * (1 + e ^ 2) / (1 - e ^ 2) := by
  have h : 1 - e ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  field_simp
  ring

theorem example_factors :
    (1 + (3/4:ℝ)) / (1 - 3/4) = 7 ∧ (1 + (3/4:ℝ) ^ 2) / (1 - (3/4) ^ 2) = 25 / 7 := by
  norm_num

theorem geom (e : ℝ) (N : ℕ) : (Finset.range N).sum (fun n => e ^ n) * (1 - e) = 1 - e ^ N := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem glide_to_roll : (1:ℝ) / (1 + 2 / 5) = 5 / 7 ∧ (1:ℝ) / (1 + 2 / 3) = 3 / 5 := by
  norm_num

theorem stacked (m M v : ℝ) (h : M + m ≠ 0) :
    ((m - M) * (-v) + 2 * M * v) / (M + m) = (3 * M - m) * v / (M + m) := by
  congr 1; ring

theorem stacked_example :
    (7.06:ℝ) < ((3 * 0.62 - 0.058) / (0.62 + 0.058)) ^ 2 ∧
    ((3 * 0.62 - 0.058) / (0.62 + 0.058)) ^ 2 < (7.07:ℝ) := by
  constructor <;> norm_num

end WikiPhysics.BouncingBall
