import WikiPhysics.Basic

/-!
# Lorentz covariance (קווריאנטיות לורנץ)

* A boost along x (γ²(1−β²) = 1) preserves the interval c²t² − x², the invariant mass
  E²/c² − p², and satisfies Λᵀ η Λ = η.
* A tensor that vanishes in one frame vanishes in every frame.
* The field invariants B² − E²/c² and E·B are unchanged by a boost.
* Relativistic velocity addition: light from a moving source still moves at c.
* Experiment: Alväger et al. (CERN, 1964), photons from π⁰ decay at v = 0.99975c,
  c' = c + k v with k = (−3 ± 13)×10⁻⁵. Lorentz (k = 0) is inside the error bar;
  ballistic emission theory (k = 1) is excluded.
-/

namespace WikiPhysics.LorentzCovariance

/-- Boost along x preserves the interval. -/
theorem interval_invariant (γ β ct x : ℝ) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    (γ * (ct - β * x)) ^ 2 - (γ * (x - β * ct)) ^ 2 = ct ^ 2 - x ^ 2 := by
  linear_combination (ct ^ 2 - x ^ 2) * hγ

/-- … and the mass shell (E/c, p) in the same way. -/
theorem mass_invariant (γ β Ec p : ℝ) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    (γ * (Ec - β * p)) ^ 2 - (γ * (p - β * Ec)) ^ 2 = Ec ^ 2 - p ^ 2 := by
  linear_combination (Ec ^ 2 - p ^ 2) * hγ

def eta : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def boost (γ β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![γ, -γ * β; -γ * β, γ]

/-- The defining property of a Lorentz transformation, Λᵀ η Λ = η. -/
theorem boost_preserves_metric (γ β : ℝ) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    (boost γ β).transpose * eta * boost γ β = eta := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boost, eta, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | linear_combination hγ
    | linear_combination (-1 : ℝ) * hγ
    | ring

/-- Composition of collinear boosts is a boost with the relativistic sum of velocities. -/
theorem boost_compose (γ₁ β₁ γ₂ β₂ : ℝ) :
    boost γ₂ β₂ * boost γ₁ β₁ = boost (γ₁ * γ₂ * (1 + β₁ * β₂)) ((β₁ + β₂) / (1 + β₁ * β₂))
      ∨ 1 + β₁ * β₂ = 0 := by
  by_cases h : 1 + β₁ * β₂ = 0
  · exact Or.inr h
  · left
    have h' : 1 + β₂ * β₁ ≠ 0 := by rw [mul_comm]; exact h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boost, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- If all components vanish in one frame, they vanish in every frame. -/
theorem zero_tensor_stays_zero (Λ : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.mulVec Λ (0 : Fin 4 → ℝ) = 0 := Matrix.mulVec_zero Λ

/-! ## Electromagnetic invariants, with e = E/c and u = v/c -/

theorem EdotB_invariant (γ u ex ey ez bx by_ bz : ℝ) (hγ : γ ^ 2 * (1 - u ^ 2) = 1) :
    ex * bx + (γ * (ey - u * bz)) * (γ * (by_ + u * ez)) + (γ * (ez + u * by_)) * (γ * (bz - u * ey))
      = ex * bx + ey * by_ + ez * bz := by
  linear_combination (ey * by_ + ez * bz) * hγ

theorem B2E2_invariant (γ u ex ey ez bx by_ bz : ℝ) (hγ : γ ^ 2 * (1 - u ^ 2) = 1) :
    (bx ^ 2 + (γ * (by_ + u * ez)) ^ 2 + (γ * (bz - u * ey)) ^ 2)
      - (ex ^ 2 + (γ * (ey - u * bz)) ^ 2 + (γ * (ez + u * by_)) ^ 2)
      = (bx ^ 2 + by_ ^ 2 + bz ^ 2) - (ex ^ 2 + ey ^ 2 + ez ^ 2) := by
  linear_combination (by_ ^ 2 + bz ^ 2 - ey ^ 2 - ez ^ 2) * hγ

/-! ## Light from a moving source -/

/-- Relativistic addition of c and v gives c. -/
theorem light_speed_addition (c v : ℝ) (hc : c ≠ 0) (hcv : c + v ≠ 0) :
    (c + v) / (1 + v * c / c ^ 2) = c := by
  have h1 : 1 + v * c / c ^ 2 = (c + v) / c := by
    field_simp <;> ring
  rw [h1]
  field_simp <;> ring

/-- Speed of the π⁰ (E = 6 GeV, m = 135 MeV): β > 0.9997. -/
theorem pion_speed : (0.9997 : ℝ) < Real.sqrt (1 - (0.135 / 6) ^ 2) := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- c' = c + k v. Measured: k = (−3 ± 13)×10⁻⁵. -/
axiom kAlvager : ℝ
axiom kAlvager_bar : (pm (-3e-5) 13e-5).mem kAlvager

theorem lorentz_within_error_bar : (pm (-3e-5) 13e-5).mem 0 := by
  constructor <;> norm_num

theorem emission_theory_excluded : ¬ (pm (-3e-5) 13e-5).mem 1 := by
  rintro ⟨_, h⟩; norm_num at h

/-- The ballistic prediction is more than 7000 error bars away. -/
theorem emission_sigma : 7000 * 13e-5 < (1 : ℝ) - (-3e-5) := by norm_num

end WikiPhysics.LorentzCovariance
