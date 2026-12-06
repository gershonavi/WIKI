import WikiPhysics.Basic

/-!
# Women in physics — Ghez's group and the relativistic redshift of S0-2

* Experimental axiom: Υ = 0.88 ± 0.17 at the 2018 pericentre of S0-2 (Do, Hees, Ghez et al., Science 365, 664 (2019)).
* Theory: general relativity, Υ = 1 — inside. Excluded: Newtonian gravity, Υ = 0.
* Worked numbers: the curie from radium-226, the Meitner–Frisch Coulomb estimate, the magic numbers,
  the 201 km/s redshift of S0-2.
-/

namespace WikiPhysics.WomenInPhysics

axiom Upsilon : ℝ
axiom Upsilon_measured : (pm 0.88 0.17).mem Upsilon

theorem gr_within_error_bar : (pm 0.88 0.17).mem 1 := by constructor <;> norm_num

theorem newtonian_excluded : ¬ (pm 0.88 0.17).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Activity of 1 g of Ra-226: λN = ln 2/(1600 yr) × N_A/226.0254 ≈ 3.66 × 10¹⁰ s⁻¹. -/
theorem curie : 3.65e10 < Real.log 2 / (1600 * 3.15576e7) * (6.02214076e23 / 226.0254) ∧
    Real.log 2 / (1600 * 3.15576e7) * (6.02214076e23 / 226.0254) < 3.67e10 := by
  have l1 := Real.log_two_gt_d9; have l2 := Real.log_two_lt_d9
  constructor <;> nlinarith

/-- Two touching Pd-like fragments (Z = 46, d = 11.77 fm): e²Z²/(4πε₀d) = 1.44 × 2116/11.772 ≈ 259 MeV. -/
theorem fission_coulomb : (258 : ℝ) < 1.44 * 46 ^ 2 / 11.772 ∧ (1.44 * 46 ^ 2 / 11.772 : ℝ) < 259 := by
  constructor <;> norm_num

/-- Harmonic-oscillator shells 2, 8, 20, 40, 70, 112 and the spin–orbit intruders 28, 50, 82, 126. -/
theorem magic_numbers : (2 + 6 + 12 : ℕ) = 20 ∧ 20 + 8 = 28 ∧ 2 + 6 + 12 + 20 + 10 = 50 ∧
    2 + 6 + 12 + 20 + 30 + 12 = 82 ∧ 2 + 6 + 12 + 20 + 30 + 42 + 14 = 126 := by decide

/-- S0-2 at pericentre: (GM/r_p + v²/2)/c with GM/r_p = v²/(1+e): about 201 km/s. -/
theorem s02_redshift : (201 : ℝ) < (7650 ^ 2 / 1.886 + 7650 ^ 2 / 2) / 299792.458 ∧
    ((7650 : ℝ) ^ 2 / 1.886 + 7650 ^ 2 / 2) / 299792.458 < 202 := by
  constructor <;> norm_num

end WikiPhysics.WomenInPhysics
