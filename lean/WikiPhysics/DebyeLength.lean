import WikiPhysics.Basic

/-!
# Debye length — אורך דביי

* `screened_solution`: u = e^{−r/λ} satisfies u″ = u/λ², so φ = u/r solves the linearised Poisson–Boltzmann equation.
* `cloud_charge`: the derivative of 1 − (1+x)e^{−x} is x e^{−x}, i.e. the charge of the cloud inside x Debye lengths.
* `thermal_over_plasma`: (kT/m)/(n e²/(ε m)) = ε k T/(n e²).
* `plasma_coefficient`: 69.0 m for T/n = 1; `water_coefficient`: λ² c between 0.0924 and 0.0925 nm² at 25 °C with ε_r = 78.4.

**Experimental axioms**: decay length of the force between mica surfaces in NaCl solutions (A. M. Smith, A. A. Lee, S. Perkin, arXiv:1607.03926, Table S2, published bars):
3.0 ± 0.3 nm at 0.01 M, 1.4 ± 0.3 at 0.05 M, 3.2 ± 0.4 at 4.93 M.
`dilute_within_error_bar`: 0.304/√c lies in the bar at 0.01 M; `dilute2_within_error_bar` at 0.05 M (stated with squares). `concentrated_outside_error_bar`: at 4.93 M the formula
gives less than 0.14 nm, more than ten times below the measurement.
ε_r = 78.4 of water is a textbook value and not an axiom.

**Not checked:** the nonlinear equation, Thomas–Fermi screening, activity coefficients.
-/

namespace WikiPhysics.DebyeLength

noncomputable section

/-- vacuum permittivity (CODATA 2022, rounded), F/m -/
def eps0 : ℝ := 8.8541878188e-12

theorem screened_solution (l r : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.exp (-x / l)) (-(1 / l) * Real.exp (-r / l)) r ∧
    HasDerivAt (fun x : ℝ => -(1 / l) * Real.exp (-x / l)) (Real.exp (-r / l) / l ^ 2) r := by
  have h1 : HasDerivAt (fun x : ℝ => -x / l) (-1 / l) r := ((hasDerivAt_id' r).neg).div_const l
  have h2 := h1.exp
  constructor
  · convert h2 using 1; ring
  · have h3 := h2.const_mul (-(1 / l))
    convert h3 using 1
    first | (field_simp; done) | (field_simp; ring1)

theorem cloud_charge (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - (1 + t) * Real.exp (-t)) (x * Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x := ((hasDerivAt_id' x).neg).exp
  have h2 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
  have h3 := (h2.mul h1).const_sub 1
  convert h3 using 1
  ring

theorem thermal_over_plasma (k T m n q ε : ℝ) (hm : m ≠ 0) (hn : n ≠ 0) (hq : q ≠ 0) (hε : ε ≠ 0) :
    (k * T / m) / (n * q ^ 2 / (ε * m)) = ε * k * T / (n * q ^ 2) := by
  first | (field_simp; done) | (field_simp; ring1)

theorem plasma_coefficient : (69.0 : ℝ) ^ 2 < eps0 * kB / e ^ 2 ∧ eps0 * kB / e ^ 2 < (69.1 : ℝ) ^ 2 := by
  unfold eps0 kB e; constructor <;> norm_num

/-- λ² c in nm² mol/L -/
def waterCoef : ℝ := 78.4 * eps0 * kB * 298.15 / (2 * 1000 * NA * e ^ 2) * 1e18

theorem water_coefficient : (0.0924 : ℝ) < waterCoef ∧ waterCoef < (0.0925 : ℝ) := by
  unfold waterCoef eps0 kB NA e; constructor <;> norm_num

axiom lam001 : ℝ
axiom lam005 : ℝ
axiom lam493 : ℝ
/-- nm -/
axiom lam001_bar : (pm 3.0 0.3).mem lam001
axiom lam005_bar : (pm 1.4 0.3).mem lam005
axiom lam493_bar : (pm 3.2 0.4).mem lam493

theorem dilute_within_error_bar : (3.0 - 0.3 : ℝ) ^ 2 < waterCoef / 0.01 ∧ waterCoef / 0.01 < (3.0 + 0.3 : ℝ) ^ 2 := by
  obtain ⟨a, b⟩ := water_coefficient
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem dilute2_within_error_bar : (1.4 - 0.3 : ℝ) ^ 2 < waterCoef / 0.05 ∧ waterCoef / 0.05 < (1.4 + 0.3 : ℝ) ^ 2 := by
  obtain ⟨a, b⟩ := water_coefficient
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem concentrated_outside_error_bar : waterCoef / 4.93 < (0.14 : ℝ) ^ 2 ∧ 10 * 0.14 < lam493 := by
  obtain ⟨a, b⟩ := water_coefficient
  obtain ⟨p, _⟩ := lam493_bar
  constructor
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · exact lt_of_lt_of_le (by norm_num) p

end

end WikiPhysics.DebyeLength
