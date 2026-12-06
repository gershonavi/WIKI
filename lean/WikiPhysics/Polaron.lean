import WikiPhysics.Basic

/-!
# Polaron (פולרון)

* **Fröhlich coupling** in SI-friendly form α = (1/ε∞ − 1/εₛ)·√(Ry·(m*/mₑ)/ħω_LO), with Ry = 13.6057 eV.
  GaAs (m* = 0.067, ε∞ = 10.9, εₛ = 12.9, ħω_LO = 36.25 meV): α² between 0.0050 and 0.0052,
  i.e. α ≈ 0.071.
* **Weak coupling.** Second-order perturbation theory: the q-integral ∫₀^∞ dq/(A + Bq²) = π/(2√(AB))
  and the prefactors combine to exactly −αħω. The algebraic identity
  (ħω)²·(2α/π)·(1/ω)·(π/(2ħ)) = αħω is proved here.
  Mass: 1 + α/6 + 0.0236α²: GaAs (α = 0.068) between 1.011 and 1.012; AgBr (α = 1.53) between 1.31 and 1.32.
* **Strong coupling** (Landau–Pekar): E ≈ −0.108513 α² ħω. At α = 10 the truncated weak-coupling
  series gives −11.59 ħω and Landau–Pekar −10.85 ħω; neither is exact there (Feynman's variational
  method interpolates). Both numbers are recorded.
* **Lyddane–Sachs–Teller** (the polar coupling 1/ε∞ − 1/εₛ ≠ 0 is the LO–TO splitting):
  ω_LO²/ω_TO² = εₛ/ε∞. GaAs Raman: 291.9 and 268.6 cm⁻¹ → ratio² between 1.180 and 1.182.
  Measured dielectric ratio εₛ/ε∞ = 1.184 ± 0.02 (spread of literature values, our estimate):
  LST inside; a non-polar crystal (ratio 1, as in Si, where LO = TO) excluded.
-/

namespace WikiPhysics.Polaron

theorem gaas_alpha_sq : (0.0050 : ℝ) < (1 / 10.9 - 1 / 12.9) ^ 2 * (13.6057 * 0.067 / 0.03625) ∧
    (1 / 10.9 - 1 / 12.9 : ℝ) ^ 2 * (13.6057 * 0.067 / 0.03625) < 0.0052 := by norm_num

theorem weak_coupling_energy (ℏ ω α : ℝ) (hh : ℏ ≠ 0) (hw : ω ≠ 0) (hp : Real.pi ≠ 0) :
    (ℏ * ω) ^ 2 * (2 * α / Real.pi) * (1 / ω) * (Real.pi / (2 * ℏ)) = α * ℏ * ω := by
  first | (field_simp; ring) | field_simp

theorem q_integral_prefactors (ℏ m ω : ℝ) (hh : 0 < ℏ) (hm : 0 < m) (hw : 0 < ω) :
    Real.sqrt (ℏ / (2 * m * ω)) * Real.sqrt (2 * m / (ℏ * ω)) = 1 / ω := by
  rw [← Real.sqrt_mul (by positivity)]
  have : ℏ / (2 * m * ω) * (2 * m / (ℏ * ω)) = (1 / ω) ^ 2 := by
    first | (field_simp; ring) | field_simp
  rw [this, Real.sqrt_sq (by positivity)]

theorem mass_gaas : (1.011 : ℝ) < 1 + 0.068 / 6 + 0.0236 * 0.068 ^ 2 ∧ 1 + 0.068 / 6 + 0.0236 * (0.068 : ℝ) ^ 2 < 1.012 := by
  norm_num

theorem mass_agbr : (1.31 : ℝ) < 1 + 1.53 / 6 + 0.0236 * 1.53 ^ 2 ∧ 1 + 1.53 / 6 + 0.0236 * (1.53 : ℝ) ^ 2 < 1.32 := by
  norm_num

theorem alpha10_numbers : -0.108513 * (10 : ℝ) ^ 2 = -10.8513 ∧ -(10 : ℝ) - 0.0159 * 10 ^ 2 = -11.59 := by norm_num

theorem lst_raman : (1.180 : ℝ) < (291.9 / 268.6) ^ 2 ∧ (291.9 / 268.6 : ℝ) ^ 2 < 1.182 := by norm_num

axiom dielectricRatio : ℝ
axiom dielectricRatio_bar : (pm 1.184 0.02).mem dielectricRatio

theorem lst_within_error_bar : (pm 1.184 0.02).mem ((291.9 / 268.6) ^ 2) := by
  constructor <;> norm_num

theorem nonpolar_excluded : ¬ (pm 1.184 0.02).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-! ## Pekar's strong-coupling estimate with a Gaussian trial function
(units ħ = m = ω = 1; E(σ) = 3/(4σ²) − α/(√π σ); write u = 1/σ and s = √π) -/

theorem pekar_square (α u s : ℝ) (hs : s ≠ 0) :
    3 / 4 * u ^ 2 - α * u / s + α ^ 2 / (3 * s ^ 2) = 3 / 4 * (u - 2 * α / (3 * s)) ^ 2 := by
  first | (field_simp; ring) | field_simp

/-- The Gaussian Pekar energy is bounded below by −α²/(3π), with equality at u = 2α/(3√π). -/
theorem pekar_bound (α u : ℝ) :
    -(α ^ 2) / (3 * Real.pi) ≤ 3 / 4 * u ^ 2 - α * u / Real.sqrt Real.pi := by
  have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have key := pekar_square α u (Real.sqrt Real.pi) hs
  rw [hsq] at key
  have : 0 ≤ 3 / 4 * (u - 2 * α / (3 * Real.sqrt Real.pi)) ^ 2 := by positivity
  have e : -(α ^ 2) / (3 * Real.pi) = -(α ^ 2 / (3 * Real.pi)) := by ring
  rw [e]; linarith

/-- 1/(3π) is between 0.1061 and 0.1062; the exact Pekar constant 0.108513 is 2.2% deeper. -/
theorem gaussian_constant : (0.1061 : ℝ) < 1 / (3 * Real.pi) ∧ 1 / (3 * Real.pi) < 0.1062 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < 3 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.Polaron
