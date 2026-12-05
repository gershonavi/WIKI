import WikiPhysics.Basic

/-!
# Electric flux

Checks for the Hebrew article "שטף חשמלי":

* flat surface: `Φ = E A cos θ` is largest at `θ = 0` and vanishes at `θ = π/2`;
* point charge and a sphere: `E · 4πr² = Q/ε₀`, independent of `r`;
* Gaussian pillbox for a charged plane, `E = σ/2ε₀`, and a cylinder for a line charge,
  `E = λ/(2πε₀ r)`;
* a charge at the centre of a cube sends `Q/6ε₀` through each face; at a corner, `Q/24ε₀`
  through each far face;
* the antiderivative giving the flux of a point charge through a plane at distance `d`:
  `d/dρ (-d/√(ρ²+d²)) = dρ/(ρ²+d²)^{3/2}`, so the plane catches half the flux, `q/2ε₀`;
* Coulomb's constant `1/(4πε₀) ≈ 8.9875·10⁹` from the measured `ε₀` (axiom with error bar).
-/

namespace WikiPhysics.ElectricFlux

open WikiPhysics

/-- `Φ = E A cos θ ≤ E A`. -/
theorem flat_max (E A θ : ℝ) (hE : 0 ≤ E) (hA : 0 ≤ A) : E * A * Real.cos θ ≤ E * A := by
  have := Real.cos_le_one θ
  have h0 : 0 ≤ E * A := mul_nonneg hE hA
  nlinarith

theorem flat_zero (E A : ℝ) : E * A * Real.cos (Real.pi / 2) = 0 := by
  rw [Real.cos_pi_div_two]; ring

/-- Sphere around a point charge: field times area is `Q/ε₀` for every radius. -/
theorem sphere (Q ε₀ r : ℝ) (hε : ε₀ ≠ 0) (hr : r ≠ 0) :
    Q / (4 * Real.pi * ε₀ * r ^ 2) * (4 * Real.pi * r ^ 2) = Q / ε₀ := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp <;> ring

/-- Pillbox: the field `E = σ/2ε₀` makes the flux `2EA` out of both faces equal to `σA/ε₀`. -/
theorem plane (σ ε₀ A : ℝ) (hε : ε₀ ≠ 0) : 2 * (σ / (2 * ε₀)) * A = σ * A / ε₀ := by
  field_simp <;> ring

/-- Cylinder around a line charge: `E = λ/(2πε₀ r)` gives `E · 2πrL = λL/ε₀`. -/
theorem line (lam ε₀ r L : ℝ) (hr : r ≠ 0) (hε : ε₀ ≠ 0) :
    lam / (2 * Real.pi * ε₀ * r) * (2 * Real.pi * r * L) = lam * L / ε₀ := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp <;> ring

/-- Cube: by symmetry the six faces share `Q/ε₀` equally; at a corner, eight cubes share it and
only the three far faces of each cube are crossed. -/
theorem cube (Q ε₀ : ℝ) (hε : ε₀ ≠ 0) :
    6 * (Q / (6 * ε₀)) = Q / ε₀ ∧ 8 * (3 * (Q / (24 * ε₀))) = Q / ε₀ := by
  constructor <;> field_simp <;> ring

/-- The antiderivative for the flux through a plane:
`d/dρ (-d (ρ² + d²)^{-1/2}) = d ρ / ((ρ² + d²) √(ρ² + d²))`. -/
theorem plane_flux_deriv (d ρ : ℝ) (hd : 0 < d) :
    HasDerivAt (fun r => -d / Real.sqrt (r ^ 2 + d ^ 2))
      (d * ρ / ((ρ ^ 2 + d ^ 2) * Real.sqrt (ρ ^ 2 + d ^ 2))) ρ := by
  have hpos : 0 < ρ ^ 2 + d ^ 2 := by positivity
  have h1 : HasDerivAt (fun r => r ^ 2 + d ^ 2) (2 * ρ) ρ := by
    simpa using (hasDerivAt_pow 2 ρ).add_const (d ^ 2)
  have h2 := h1.sqrt hpos.ne'
  have hs : 0 < Real.sqrt (ρ ^ 2 + d ^ 2) := Real.sqrt_pos.mpr hpos
  have h3 := (hasDerivAt_const ρ (-d)).div h2 hs.ne'
  convert h3 using 1
  have hsq : Real.sqrt (ρ ^ 2 + d ^ 2) ^ 2 = ρ ^ 2 + d ^ 2 := Real.sq_sqrt hpos.le
  generalize Real.sqrt (ρ ^ 2 + d ^ 2) = S at hsq hs ⊢
  rw [← hsq]
  field_simp
  ring

/-- The antiderivative goes from `-1` at `ρ = 0` to `0` at infinity: the integral of the
normalized flux density is 1, i.e. the plane catches `q/2ε₀`. -/
theorem plane_flux_value (d : ℝ) (hd : 0 < d) : -d / Real.sqrt (0 ^ 2 + d ^ 2) = -1 := by
  have hd' : d ≠ 0 := hd.ne'
  rw [show (0 : ℝ) ^ 2 + d ^ 2 = d ^ 2 by ring, Real.sqrt_sq hd.le, neg_div, div_self hd']

/-- Vacuum permittivity (F/m), CODATA 2018. -/
axiom ε₀ : ℝ
axiom ε₀_bar : (pm 8.8541878128e-12 1.3e-21).mem ε₀

/-- Coulomb's constant `k = 1/(4πε₀)` lies between `8.987·10⁹` and `8.988·10⁹` N·m²/C². -/
theorem coulomb_constant :
    (8.987e9 : ℝ) < 1 / (4 * Real.pi * ε₀) ∧ 1 / (4 * Real.pi * ε₀) < (8.988e9 : ℝ) := by
  obtain ⟨h1, h2⟩ := ε₀_bar
  simp only [pm] at h1 h2
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hε : 0 < ε₀ := by linarith
  have hpos : 0 < 4 * Real.pi * ε₀ := by positivity
  have lo : (3.1415 : ℝ) * (8.8541878128e-12 - 1.3e-21) ≤ Real.pi * ε₀ :=
    mul_le_mul p1.le h1 (by norm_num) Real.pi_pos.le
  have hi : Real.pi * ε₀ ≤ (3.1416 : ℝ) * (8.8541878128e-12 + 1.3e-21) :=
    mul_le_mul p2.le h2 hε.le (by norm_num)
  constructor
  · rw [lt_div_iff₀ hpos]
    have : (8.987e9 : ℝ) * (4 * ((3.1416 : ℝ) * (8.8541878128e-12 + 1.3e-21))) < 1 := by norm_num
    nlinarith
  · rw [div_lt_iff₀ hpos]
    have : (1 : ℝ) < 8.988e9 * (4 * ((3.1415 : ℝ) * (8.8541878128e-12 - 1.3e-21))) := by norm_num
    nlinarith

end WikiPhysics.ElectricFlux
