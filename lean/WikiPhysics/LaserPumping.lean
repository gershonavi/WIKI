import WikiPhysics.Basic

/-!
# Laser pumping (שאיבת לייזר)

No experimental axiom. The article derives how much pumping is needed; its numbers use rounded handbook values for
Nd:YAG and ruby (cross-section 2.8e-23 m², lifetime 230 µs, chromium density 1.6e25 m⁻³), which vary between samples,
so no error bar is claimed.

Proved:
* `steady_state`: `R - N/τ = 0` iff `N = R τ`; `approach`: `Rτ(1-e^{-t/τ})` solves the rate equation;
* `threshold_power`, `output`: the worked four-level example (0.042 W, 0.52 W from 1 W);
* `ruby_vs_yag`: about 95 times more energy per volume for the three-level laser;
* `quantum_defect`: 24 % for 808 → 1064 nm, less than 9 % for 940 → 1030 nm;
* `nozzle`: `1 + 0.2·4² = 4.2` and `1400/4.2` K; `ellipse`: the path through a point of an ellipse via both foci is `2a`.
-/

namespace WikiPhysics.LaserPumping

noncomputable section

open Real

theorem steady_state (R N τ : ℝ) (hτ : τ ≠ 0) : R - N / τ = 0 ↔ N = R * τ := by
  constructor
  · intro h
    have h1 : N / τ = R := by linarith
    rw [div_eq_iff hτ] at h1
    exact h1
  · intro h
    rw [h]
    field_simp
    try ring

theorem approach (R k t : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun t => R / k * (1 - exp (-k * t))) (R - k * (R / k * (1 - exp (-k * t)))) t := by
  have h0 : HasDerivAt (fun t : ℝ => -k * t) (-k) t := by
    simpa using (hasDerivAt_id t).const_mul (-k)
  have h := (h0.exp.const_sub 1).const_mul (R / k)
  convert h using 1
  field_simp
  ring

/-- inversion at threshold, per m³ -/
def Nth : ℝ := 0.07 / (2 * 2.8e-23 * 0.01)

theorem Nth_value : Nth = 1.25e23 := by unfold Nth; norm_num

/-- pump photon energy, J -/
def Ep : ℝ := h * c / 808e-9

lemma Ep_bounds : (2.458e-19 : ℝ) < Ep ∧ Ep < (2.459e-19 : ℝ) := by
  unfold Ep h c
  constructor <;> norm_num

/-- absorbed pump power at threshold, W; beam radius 100 µm, length 1 cm -/
def Pth : ℝ := Nth * (π * (1e-4) ^ 2 * 0.01) * Ep / 230e-6

theorem threshold_power : (0.0419 : ℝ) < Pth ∧ Pth < (0.0421 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨e1, e2⟩ := Ep_bounds
  have hE : (0 : ℝ) < Ep := by linarith [show (0 : ℝ) < 2.458e-19 by norm_num]
  have m1 : (3.1415 : ℝ) * 2.458e-19 < π * Ep := by
    apply mul_lt_mul'' p1 e1 <;> norm_num
  have m2 : π * Ep < (3.1416 : ℝ) * 2.459e-19 := by
    apply mul_lt_mul'' p2 e2 Real.pi_pos.le hE.le
  have e : Pth = 1.25e23 * (1e-4) ^ 2 * 0.01 / 230e-6 * (π * Ep) := by
    unfold Pth; rw [Nth_value]; ring
  rw [e]
  have k : (0 : ℝ) < 1.25e23 * (1e-4) ^ 2 * 0.01 / 230e-6 := by norm_num
  constructor
  · calc (0.0419 : ℝ) < 1.25e23 * (1e-4) ^ 2 * 0.01 / 230e-6 * (3.1415 * 2.458e-19) := by norm_num
      _ < _ := mul_lt_mul_of_pos_left m1 k
  · calc _ < 1.25e23 * (1e-4) ^ 2 * 0.01 / 230e-6 * (3.1416 * 2.459e-19) := mul_lt_mul_of_pos_left m2 k
      _ < (0.0421 : ℝ) := by norm_num

theorem output : (0.51 : ℝ) < 808 / 1064 * (0.05 / 0.07) * (1 - Pth) ∧
    808 / 1064 * (0.05 / 0.07) * (1 - Pth) < (0.53 : ℝ) := by
  obtain ⟨h1, h2⟩ := threshold_power
  constructor <;> norm_num <;> linarith

/-- J/cm³: half of the chromium ions with a 550 nm photon each, against the YAG threshold -/
theorem ruby_vs_yag : (2.8 : ℝ) < 0.8e25 * 3.61e-19 / 1e6 ∧ (0.8e25 * 3.61e-19 / 1e6 : ℝ) < (2.9 : ℝ) ∧
    (90 : ℝ) < 0.8e25 * 3.61e-19 / (1.25e23 * 2.46e-19) ∧
    (0.8e25 * 3.61e-19 / (1.25e23 * 2.46e-19) : ℝ) < (100 : ℝ) := by norm_num

theorem quantum_defect : (0.24 : ℝ) < 1 - 808 / 1064 ∧ (1 - 808 / 1064 : ℝ) < (0.241 : ℝ) ∧
    (1 - 940 / 1030 : ℝ) < (0.09 : ℝ) := by norm_num

theorem nozzle : (1 + (1.4 - 1) / 2 * 4 ^ 2 : ℝ) = 4.2 ∧ (333 : ℝ) < 1400 / 4.2 ∧ (1400 / 4.2 : ℝ) < (334 : ℝ) := by
  norm_num

/-- squared distance from `(x,y)` on the ellipse to the focus `(c,0)`; with `u = x/a`, the distance is `a - c u` -/
theorem ellipse (a b c u y : ℝ) (hc : c ^ 2 = a ^ 2 - b ^ 2) (hy : y ^ 2 = b ^ 2 * (1 - u ^ 2)) :
    (a * u - c) ^ 2 + y ^ 2 = (a - c * u) ^ 2 ∧ (a * u + c) ^ 2 + y ^ 2 = (a + c * u) ^ 2 ∧
    (a - c * u) + (a + c * u) = 2 * a := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hy + (1 - u ^ 2) * hc
  · linear_combination hy + (1 - u ^ 2) * hc
  · ring

end

end WikiPhysics.LaserPumping
