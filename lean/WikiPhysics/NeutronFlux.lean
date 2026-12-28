import WikiPhysics.Basic

/-!
# Neutron flux (שטף נייטרונים)

**Experimental axioms** (10⁶ cm⁻² s⁻¹): thermal fluence rate at one point of the e_LiBANS source, by gold activation
`1.82 ± 0.04` and by an electronic detector `1.74 ± 0.03` (arXiv:1909.00762; published one-standard-deviation errors).
There is no theoretical value to compare; the theorems compare the two measurements:
* `methods_differ_at_one_sigma`: the two one-sigma intervals do not overlap;
* `methods_agree_within_nine_percent`; `tension`: the difference is 1.6 combined standard deviations.

Derivations: `reaction_rate`, `activation_solves` (the build-up formula solves the balance equation), `cosine_solves`
(the slab diffusion equation) with the criticality condition, `peak_to_average` (π/2).
Numbers: neutron density, gold rate, reactor power to flux, vessel flux, capture times.

Not checked: the 350 b effective cross section and the stellar conditions, which are rounded inputs.
-/

namespace WikiPhysics.NeutronFlux

open WikiPhysics

noncomputable section

axiom phiAu : ℝ
axiom phiAu_measured : (pm 1.82 0.04).mem phiAu
axiom phiDet : ℝ
axiom phiDet_measured : (pm 1.74 0.03).mem phiDet

theorem methods_differ_at_one_sigma : phiDet < phiAu := by
  have h1 : phiDet ≤ (1.74 : ℝ) + 0.03 := phiDet_measured.2
  have h2 : (1.82 : ℝ) - 0.04 ≤ phiAu := phiAu_measured.1
  linarith

theorem methods_agree_within_nine_percent : phiAu - phiDet < 0.09 * phiDet := by
  have h1 : (1.74 : ℝ) - 0.03 ≤ phiDet := phiDet_measured.1
  have h2 : phiAu ≤ (1.82 : ℝ) + 0.04 := phiAu_measured.2
  linarith

theorem tension : ((1.82 - 1.74) / 1.6 : ℝ) ^ 2 = 0.04 ^ 2 + 0.03 ^ 2 := by norm_num

/-- track length per volume and time times the reaction probability per length -/
theorem reaction_rate (n v N s dt : ℝ) (hdt : dt ≠ 0) : (n * (v * dt)) * (N * s) / dt = N * s * (n * v) := by
  field_simp

theorem activation_solves (P lam t : ℝ) (hl : lam ≠ 0) :
    HasDerivAt (fun t : ℝ => P / lam * (1 - Real.exp (-lam * t)))
      (P - lam * (P / lam * (1 - Real.exp (-lam * t)))) t := by
  have h1 : HasDerivAt (fun t : ℝ => -lam * t) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have h2 := ((h1.exp).const_sub 1).const_mul (P / lam)
  convert h2 using 1
  field_simp
  try ring

/-- `φ = A cos(k x)` satisfies `D φ'' + (S) φ = 0` when `S = D k²` -/
theorem cosine_solves (D A k x S : ℝ) (hS : S = D * k ^ 2) :
    ∃ p' p'' : ℝ → ℝ, (∀ y, HasDerivAt (fun y => A * Real.cos (k * y)) (p' y) y) ∧
      (∀ y, HasDerivAt p' (p'' y) y) ∧ D * p'' x + S * (A * Real.cos (k * x)) = 0 := by
  have hk : ∀ y : ℝ, HasDerivAt (fun y : ℝ => k * y) k y := fun y => by
    simpa using (hasDerivAt_id y).const_mul k
  refine ⟨fun y => A * (-Real.sin (k * y) * k), fun y => A * (-(Real.cos (k * y) * k) * k), ?_, ?_, ?_⟩
  · intro y; exact ((hk y).cos).const_mul A
  · intro y; exact (((hk y).sin.neg).mul_const k).const_mul A
  · rw [hS]; ring

/-- average of the cosine over the slab is `2/π` of the peak -/
theorem peak_to_average : (∫ x in (-(Real.pi / 2))..(Real.pi / 2), Real.cos x) / Real.pi = 2 / Real.pi := by
  rw [integral_cos, Real.sin_neg, Real.sin_pi_div_two]; norm_num

theorem density : (4.5e8 : ℝ) < 1e14 / 2.2e5 ∧ 1e14 / 2.2e5 < (4.6e8 : ℝ) := by constructor <;> norm_num

/-- one gram of gold at `1.82e6` -/
theorem gold_rate : (5.4e5 : ℝ) < 6.02214076e23 / 196.96657 * 98.69e-24 * 1.82e6 ∧
    6.02214076e23 / 196.96657 * 98.69e-24 * 1.82e6 < (5.5e5 : ℝ) := by constructor <;> norm_num

theorem reactor : (9.3e19 : ℝ) < 3e9 / (200e6 * 1.602176634e-19) ∧
    3e9 / (200e6 * 1.602176634e-19) < (9.4e19 : ℝ) ∧
    (3.4e13 : ℝ) < 9.4e19 / (7.7e27 * 350e-24) ∧ 9.4e19 / (7.7e27 * 350e-24) < (3.5e13 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem vessel : (6.4e10 : ℝ) < 6.5e19 / (32 * 3.156e7) ∧ 6.5e19 / (32 * 3.156e7) < (6.5e10 : ℝ) := by
  constructor <;> norm_num

theorem capture_times : (1 : ℝ) / (2e16 * 1e-25) = 5e8 ∧ (15 : ℝ) < 5e8 / 3.156e7 ∧ 5e8 / 3.156e7 < (16 : ℝ) ∧
    (1 : ℝ) / (1e32 * 1e-25) = 1e-7 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.NeutronFlux
