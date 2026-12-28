import WikiPhysics.Basic

/-!
# Scalar (physics) — סקלר

* No experimental axiom: invariance statements and given numbers.
* `dot_rotation`: a·b is unchanged by a rotation of the axes. `work_example`: 30 J and 5 N in both frames.
* `interval_invariant`: (ct)² − x² is unchanged by a Lorentz boost (γ²(1−β²) = 1). `three_observers`: 9 s².
* `charge_current`: (cρ)² − J² = (cρ₀)². `parity_triple`: a·(b×c) changes sign under inversion.
* `temperature`: the same field value in the two coordinate systems.
-/

namespace WikiPhysics.ScalarPhysics

noncomputable section

theorem dot_rotation (ax ay bx bY t : ℝ) :
    (ax * Real.cos t + ay * Real.sin t) * (bx * Real.cos t + bY * Real.sin t)
      + (-ax * Real.sin t + ay * Real.cos t) * (-bx * Real.sin t + bY * Real.cos t)
      = ax * bx + ay * bY := by
  have h1 := Real.sin_sq_add_cos_sq t
  linear_combination (ax * bx + ay * bY) * h1

theorem work_example : (4.8 : ℝ) * 8 + 1.4 * (-6) = 3 * 10 + 4 * 0 ∧ (4.8 : ℝ) ^ 2 + 1.4 ^ 2 = 3 ^ 2 + 4 ^ 2 := by
  constructor <;> norm_num

theorem wind : (108 : ℝ) ^ 2 + 144 ^ 2 = 180 ^ 2 := by norm_num

theorem interval_invariant (T x b g : ℝ) (hg : g ^ 2 * (1 - b ^ 2) = 1) :
    (g * (T - b * x)) ^ 2 - (g * (x - b * T)) ^ 2 = T ^ 2 - x ^ 2 := by
  linear_combination (T ^ 2 - x ^ 2) * hg

theorem three_observers : (5 : ℝ) ^ 2 - 4 ^ 2 = 9 ∧
    (1.25 * (5 - 0.6 * 4) : ℝ) ^ 2 - (1.25 * (4 - 0.6 * 5)) ^ 2 = 9 := by
  constructor <;> norm_num

theorem charge_current (r0 g b cc : ℝ) (hg : g ^ 2 * (1 - b ^ 2) = 1) :
    (cc * (g * r0)) ^ 2 - (g * r0 * (b * cc)) ^ 2 = (cc * r0) ^ 2 := by
  linear_combination (cc * r0) ^ 2 * hg

def triple (a b d : Fin 3 → ℝ) : ℝ :=
  a 0 * (b 1 * d 2 - b 2 * d 1) + a 1 * (b 2 * d 0 - b 0 * d 2) + a 2 * (b 0 * d 1 - b 1 * d 0)

theorem parity_triple (a b d : Fin 3 → ℝ) :
    triple (fun i => -a i) (fun i => -b i) (fun i => -d i) = -triple a b d := by
  unfold triple; ring

theorem kinetic : (1 / 2 : ℝ) * 1000 * 20 ^ 2 = 200000 ∧ (1 / 2 : ℝ) * 1000 * (20 - 30) ^ 2 = 50000 := by
  constructor <;> norm_num

theorem temperature (x' y' : ℝ) : 20 + 2 * (0.8 * x' - 0.6 * y') = 20 + 1.6 * x' - 1.2 * y' := by ring

theorem temperature_point : (20 : ℝ) + 1.6 * 4 - 1.2 * (-3) = 20 + 2 * 5 := by norm_num

end

end WikiPhysics.ScalarPhysics
