import WikiPhysics.Basic

/-!
# Meissner effect — אפקט מייסנר

* No experimental axiom: Tc = 3.72 K and Bc0 = 30.5 mT of tin enter as table values.
* `decay_solves`: B₀ e^{−x/λ} satisfies B'' = B/λ² (first and second derivative).
* `cylinder_surface`, `cylinder_side`: the field outside the cylinder is tangential on the surface and doubled at the side.
* `onset`, `complete`: Bc(T) = 8 mT between 3.19 and 3.20 K; Bc(T) = 16 mT between 2.56 and 2.57 K.
* `entropy`: the derivative of Bc²/(2μ₀) is Bc Bc'/μ₀. `heat_jump`: (Tc/μ₀)(2Bc0/Tc)² = 4Bc0²/(μ₀Tc).
* `diamagnet`: B = μ₀(H + M) = 0 gives M = −H. `condensation`: 370 J/m³. `pressure`: 0.5 T.
* `photon_mass`: 197.3/50 eV. `flux_quantum`: h/2e.
* Not proved: the London equation (a physical postulate), the BCS origin, the parabolic law of Bc(T).
-/

namespace WikiPhysics.MeissnerEffect

noncomputable section

theorem decay_first (B0 l x : ℝ) :
    HasDerivAt (fun s => B0 * Real.exp (-(1 / l) * s)) (-(1 / l) * (B0 * Real.exp (-(1 / l) * x))) x := by
  have h0 : HasDerivAt (fun s : ℝ => -(1 / l) * s) (-(1 / l)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(1 / l))
  have h := (h0.exp).const_mul B0
  have e : -(1 / l) * (B0 * Real.exp (-(1 / l) * x)) = B0 * (Real.exp (-(1 / l) * x) * -(1 / l)) := by ring
  rw [e]; exact h

theorem decay_solves (B0 l x : ℝ) :
    HasDerivAt (fun s => -(1 / l) * (B0 * Real.exp (-(1 / l) * s)))
      (1 / l ^ 2 * (B0 * Real.exp (-(1 / l) * x))) x := by
  have h := (decay_first B0 l x).const_mul (-(1 / l))
  have e : 1 / l ^ 2 * (B0 * Real.exp (-(1 / l) * x)) =
      -(1 / l) * (-(1 / l) * (B0 * Real.exp (-(1 / l) * x))) := by
    ring
  rw [e]; exact h

theorem cylinder_surface (B0 a c0 : ℝ) (ha : a ≠ 0) : B0 * (1 - a ^ 2 / a ^ 2) * c0 = 0 := by
  rw [div_self (pow_ne_zero 2 ha)]; ring

theorem cylinder_side (B0 a : ℝ) (ha : a ≠ 0) : B0 * (1 + a ^ 2 / a ^ 2) = 2 * B0 := by
  rw [div_self (pow_ne_zero 2 ha)]; ring

def Bc (T : ℝ) : ℝ := 30.5 * (1 - (T / 3.72) ^ 2)

theorem onset : Bc 3.20 < 8 ∧ 8 < Bc 3.19 := by unfold Bc; constructor <;> norm_num
theorem complete : Bc 2.57 < 16 ∧ 16 < Bc 2.56 := by unfold Bc; constructor <;> norm_num

theorem entropy (B : ℝ → ℝ) (B' T mu : ℝ) (h : HasDerivAt B B' T) :
    HasDerivAt (fun s => B s * B s / (2 * mu)) (B T * B' / mu) T := by
  have h2 := (h.mul h).div_const (2 * mu)
  have e : B T * B' / mu = (B' * B T + B T * B') / (2 * mu) := by
    rw [mul_comm B' (B T), ← two_mul, mul_div_mul_left _ _ (two_ne_zero)]
  rw [e]; exact h2

theorem heat_jump (Tc B0 mu : ℝ) (ht : Tc ≠ 0) (hm : mu ≠ 0) :
    Tc / mu * (2 * B0 / Tc) ^ 2 = 4 * B0 ^ 2 / (mu * Tc) := by
  first | (field_simp; ring) | field_simp

theorem diamagnet (mu H M : ℝ) (hm : mu ≠ 0) (h : mu * (H + M) = 0) : M = -H := by
  have := (mul_eq_zero.mp h).resolve_left hm
  linarith

theorem condensation : (370 : ℝ) < 0.0305 ^ 2 / (2 * 1.2566371e-6) ∧
    0.0305 ^ 2 / (2 * 1.2566371e-6) < (370.2 : ℝ) := by constructor <;> norm_num

theorem pressure : (99400 : ℝ) < 0.5 ^ 2 / (2 * 1.2566371e-6) ∧
    0.5 ^ 2 / (2 * 1.2566371e-6) < (99500 : ℝ) := by constructor <;> norm_num

theorem photon_mass : (3.94 : ℝ) < 197.3 / 50 + 0.001 ∧ (197.3 / 50 : ℝ) < 3.95 := by
  constructor <;> norm_num

theorem flux_quantum : (2.067e-15 : ℝ) < h / (2 * e) ∧ h / (2 * e) < (2.068e-15 : ℝ) := by
  unfold h e; constructor <;> norm_num

end

end WikiPhysics.MeissnerEffect
