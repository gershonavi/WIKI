import WikiPhysics.Basic

/-!
# Vacuum permittivity — the ohm from ε₀ against the quantum Hall effect

* Experimental axiom: von Klitzing constant measured through the NIST calculable capacitor
  (Jeffery et al., Metrologia 35, 83 (1998)): R_K = 25812.80831(62) Ω. We use the 2σ bar ±0.00124 Ω,
  because the result lies 1.4σ above h/e²; this is stated in the article.
* Theory: R_K = h/e² with exact SI constants (25812.807459 Ω) — inside; and the old-SI form
  R_K = μ₀c/(2α) with μ₀ = 4π × 10⁻⁷ and CODATA 2022 α (25812.807463 Ω) — inside.
* Excluded: the engineering approximation ε₀ = 10⁻⁹/(36π), which scales R_K by ε₀/ε₀' (25848.56 Ω);
  and dropping the rationalizing 4π.
* Worked identities: ε₀ = e²/(2αhc), Coulomb force of two microcoulombs, plate capacitor, energy density,
  ε₀μ₀c² = 1, 1 C = 2997924580 statC, the Thompson–Lampard symmetric root, NaCl in water.
-/

namespace WikiPhysics.VacuumPermittivity

/-- NIST 1998: R_K = 25812.80831 Ω, 2σ bar 0.00124 Ω. -/
axiom RK : ℝ
axiom RK_measured : (pm 25812.80831 0.00124).mem RK

theorem h_over_e2_within_error_bar : (pm 25812.80831 0.00124).mem (h / e ^ 2) := by
  unfold h e; constructor <;> norm_num

noncomputable def RK_oldSI : ℝ := 4 * Real.pi * 1e-7 * c / (2 * 7.2973525643e-3)

theorem old_SI_within_error_bar : (pm 25812.80831 0.00124).mem RK_oldSI := by
  have p1 := Real.pi_gt_d20; have p2 := Real.pi_lt_d20
  have hK : RK_oldSI = Real.pi * (4e-7 * 299792458 / (2 * 7.2973525643e-3)) := by
    unfold RK_oldSI c; ring
  rw [hK]
  constructor
  · change (25812.80831:ℝ) - 0.00124 ≤ _; norm_num; nlinarith
  · change _ ≤ (25812.80831:ℝ) + 0.00124; norm_num; nlinarith

/-- ε₀ ≈ 10⁻⁹/(36π) corresponds to c = 3 × 10⁸: R_K would be scaled by (3 × 10⁸/c)². -/
theorem engineering_approximation_excluded : ¬ (pm 25812.80831 0.00124).mem (h / e ^ 2 * (3e8 / c) ^ 2) := by
  unfold h e c; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem unrationalized_excluded : ¬ (pm 25812.80831 0.00124).mem (h / e ^ 2 * 4 * Real.pi) := by
  have p1 := Real.pi_gt_three
  unfold h e; rintro ⟨_, h2⟩; change _ ≤ (25812.80831:ℝ) + 0.00124 at h2; nlinarith

/-- ε₀ = e²/(2αhc) = 8.8541878188 × 10⁻¹² to the last digit. -/
theorem eps0_from_alpha : 8.85418781875e-12 < e ^ 2 / (2 * 7.2973525643e-3 * h * c) ∧
    e ^ 2 / (2 * 7.2973525643e-3 * h * c) < 8.85418781885e-12 := by
  unfold e h c; constructor <;> norm_num

/-- ε₀μ₀c² = 1 with the CODATA 2022 values, to 10 digits. -/
theorem eps0_mu0_c2 : |8.8541878188e-12 * 1.25663706127e-6 * c ^ 2 - 1| < 1e-10 := by
  unfold c; rw [abs_lt]; constructor <;> norm_num

/-- Worked examples: two microcoulombs at 10 cm (0.899 N); 1 m² plates 1 mm apart (8.854 nF);
energy density at 3 MV/m (39.8 J/m³); 1 C in statcoulombs. -/
theorem examples : (8.9875517862e9 : ℝ) * 1e-12 / 0.1 ^ 2 = 0.89875517862 ∧
    (8.8541878188e-12 : ℝ) * 1 / 1e-3 = 8.8541878188e-9 ∧
    (39.8 : ℝ) < 1 / 2 * 8.8541878188e-12 * (3e6) ^ 2 ∧ 1 / 2 * 8.8541878188e-12 * (3e6 : ℝ) ^ 2 < 39.9 ∧
    (2997924580 : ℝ) ^ 2 = 8987551787368176400 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Thompson–Lampard, symmetric case: x = e^{−πC/ε₀} with 2x = 1, so C = ε₀ ln 2/π. -/
theorem thompson_lampard (eps : ℝ) (he : 0 < eps) :
    2 * Real.exp (-(Real.pi * (eps * Real.log 2 / Real.pi)) / eps) = 1 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show -(Real.pi * (eps * Real.log 2 / Real.pi)) / eps = -Real.log 2 by field_simp]
  rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- Na⁺–Cl⁻ at 0.28 nm: 1.43996/0.28 = 5.14 eV in vacuum, /80.1 ≈ 2.5 kT in water at 300 K. -/
theorem salt : (5.14 : ℝ) < 1.43996 / 0.28 ∧ (1.43996 : ℝ) / 0.28 < 5.15 ∧
    (2.48 : ℝ) < 1.43996 / 0.28 / 80.1 / 0.025852 ∧ (1.43996 : ℝ) / 0.28 / 80.1 / 0.025852 < 2.49 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.VacuumPermittivity
