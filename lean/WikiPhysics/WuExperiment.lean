import WikiPhysics.Basic

/-!
# Wu experiment — the β asymmetry of polarized ⁶⁰Co

* Experimental axiom: A(⁶⁰Co) = −1.01 ± 0.02 (Chirovsky, Lee, Sabbas, Groves & Wu, Phys. Lett. B 94, 127 (1980);
  quoted in Severijns, Beck & Naviliat-Cuncic, Rev. Mod. Phys. 78, 991 (2006)).
* Theory: V−A for the pure Gamow–Teller transition 5⁺ → 4⁺: A = −1 — inside.
* Excluded: parity conservation (A = 0) and V+A (A = +1).
* Worked identities: J·p is parity-odd, the spin-up probability (1 − β cos θ)/2, the expected asymmetry
  for P = 0.65, v/c = 0.6, the extraction A = −0.25/(0.6·0.65), Rose's polarization formula,
  the counting statistics, the electron speed at 127.7 keV.
-/

namespace WikiPhysics.WuExperiment

axiom A : ℝ
axiom A_measured : (pm (-1.01) 0.02).mem A

theorem v_minus_a_within_error_bar : (pm (-1.01) 0.02).mem (-1) := by
  constructor <;> norm_num

theorem parity_conservation_excluded : ¬ (pm (-1.01) 0.02).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem v_plus_a_excluded : ¬ (pm (-1.01) 0.02).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Under parity r ↦ −r, p ↦ −p, so L = r × p is unchanged and L·p changes sign. -/
theorem axial_vector (r p : Fin 3 → ℝ) :
    crossProduct (-r) (-p) = crossProduct r p ∧
    crossProduct (-r) (-p) ⬝ᵥ (-p) = -(crossProduct r p ⬝ᵥ p) := by
  constructor
  · simp
  · simp

/-- Helicity −β: P(spin +z) = (1−β)/2·(1+c)/2 + (1+β)/2·(1−c)/2 = (1 − βc)/2. -/
theorem spin_up_probability (β c : ℝ) :
    (1 - β) / 2 * ((1 + c) / 2) + (1 + β) / 2 * ((1 - c) / 2) = (1 - β * c) / 2 := by ring

/-- With A = −1, P = 0.65, v/c = 0.6: W(0) = 0.61, W(π) = 1.39, asymmetry −0.39. -/
theorem expected_asymmetry :
    (1 + (-1) * 0.65 * 0.6 : ℝ) = 0.61 ∧ (1 - (-1) * 0.65 * 0.6 : ℝ) = 1.39 ∧
    ((0.61 : ℝ) - 1.39) / (0.61 + 1.39) = -0.39 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Wu et al. 1957: AP v/c = −0.25 ⇒ A = −0.641 before the backscattering correction. -/
theorem raw_extraction : (-0.642 : ℝ) < -0.25 / (0.6 * 0.65) ∧ -0.25 / (0.6 * 0.65) < (-0.640 : ℝ) := by
  constructor <;> norm_num

/-- Rose's formula: P = (I+1)/(3I) · μB/kT; for ⁶⁰Co (I = 5, μ = 3.799 μ_N) in 1 T at 10 mK, P < 6 %. -/
theorem external_field_too_weak :
    (5 + 1) / (3 * 5) * (3.799 * 5.0507837e-27 * 1 / (1.380649e-23 * 0.01)) < (0.06 : ℝ) := by
  norm_num

/-- High-temperature expansion: ⟨m²⟩ over m = −I..I equals I(I+1)/3 (checked for I = 5). -/
theorem mean_square_m :
    ((-5:ℝ)^2 + (-4)^2 + (-3)^2 + (-2)^2 + (-1)^2 + 0^2 + 1^2 + 2^2 + 3^2 + 4^2 + 5^2) / 11 = 5 * 6 / 3 := by
  norm_num

/-- 5σ on an asymmetry of 0.25 needs N ≥ (5/0.25)² = 400 counts. -/
theorem counts : ((5 : ℝ) / 0.25) ^ 2 = 400 := by norm_num

/-- Kinetic energy 127.7 keV: γ = 1.25, v/c = 0.6. -/
theorem electron_speed : (1.2499:ℝ) < 1 + 127.7 / 510.999 ∧ 1 + 127.7 / 510.999 < (1.2500 : ℝ) ∧
    Real.sqrt (1 - 1 / 1.25 ^ 2) = 0.6 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show (1:ℝ) - 1 / 1.25 ^ 2 = 0.6 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- τ–θ puzzle: two pions (L = 0) have parity +1, three pions (all L = 0) have parity −1. -/
theorem tau_theta : ((-1 : ℤ)) ^ 2 = 1 ∧ ((-1 : ℤ)) ^ 3 = -1 := by decide

end WikiPhysics.WuExperiment
