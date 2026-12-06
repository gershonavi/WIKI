import WikiPhysics.Basic

/-!
# Penrose diagram (דיאגרמת פנרוז)

* Compactification of Minkowski space with U = arctan(t − r), V = arctan(t + r), R = V − U, T = V + U:
  the event t = 0, r = 1 sits at R = 2·arctan 1 = π/2, i.e. halfway to spatial infinity (R = π).
* Conformal factor: 1 + tan²U = 1/cos²U, so −du dv = −dU dV / (cos²U cos²V).
* Longest proper time from the horizon to the singularity of a Schwarzschild black hole: πGM/c³.
  GM☉/c³ = 4.925490947 µs ⇒ one solar mass: (15.47, 15.48) µs; Sgr A* (4.297·10⁶ M☉): (66.4, 66.6) s;
  M87* (6.6·10⁹ M☉): (1.02, 1.03)·10⁵ s, about 28 hours.
* Shadow of M87*: angular diameter 2√27·GM/(c²D) with M = 6.6·10⁹ M☉ (stellar dynamics), D = 16.8 Mpc is
  inside the EHT measurement 42 ± 3 µas; a shadow the size of the horizon (2·2GM/c²) is excluded.
-/

namespace WikiPhysics.PenroseDiagram

theorem unit_radius_point : 2 * Real.arctan 1 = Real.pi / 2 := by
  rw [Real.arctan_one]; ring

theorem conformal_factor (x : ℝ) (h : Real.cos x ≠ 0) : (1 + Real.tan x ^ 2)⁻¹ = Real.cos x ^ 2 :=
  Real.inv_one_add_tan_sq h

theorem infall_sun : 15.47 < Real.pi * 4.925490947 ∧ Real.pi * 4.925490947 < 15.48 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor <;> nlinarith

theorem infall_sgrA : 66.4 < Real.pi * 4.925490947e-6 * 4.297e6 ∧ Real.pi * 4.925490947e-6 * 4.297e6 < 66.6 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor <;> nlinarith

theorem infall_m87 : 1.02e5 < Real.pi * 4.925490947e-6 * 6.6e9 ∧ Real.pi * 4.925490947e-6 * 6.6e9 < 1.03e5 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor <;> nlinarith

/-- Angular size in µas of a length L (metres) at D = 16.8 Mpc. -/
noncomputable def muas (L : ℝ) : ℝ := L / (16.8 * 3.0857e22) * 2.06264806e11

axiom shadow_M87 : ℝ
axiom shadow_M87_bar : (pm 42 3).mem shadow_M87

theorem shadow_within_error_bar (s : ℝ) (h1 : 5.196 < s) (h2 : s < 5.1962) (hs : s ^ 2 = 27) :
    (pm 42 3).mem (muas (2 * s * (6.6e9 * 1476.625))) := by
  unfold muas
  constructor
  · show (42 : ℝ) - 3 ≤ 2 * s * (6.6e9 * 1476.625) / (16.8 * 3.0857e22) * 2.06264806e11
    nlinarith
  · show 2 * s * (6.6e9 * 1476.625) / (16.8 * 3.0857e22) * 2.06264806e11 ≤ (42 : ℝ) + 3
    nlinarith

theorem sqrt27_bounds : 5.196 < Real.sqrt 27 ∧ Real.sqrt 27 < 5.1962 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem horizon_size_excluded : ¬ (pm 42 3).mem (muas (2 * 2 * (6.6e9 * 1476.625))) := by
  unfold muas; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.PenroseDiagram
