import WikiPhysics.Basic

/-!
# Bubble chamber — תא בועות

* `critical_radius`: 4πr²σ − (4/3)πr³Δp is stationary at r = 2σ/Δp; `critical_work`: its value there is 16πσ³/(3Δp²).
* `sagitta`: s = R − √(R² − L²/4) satisfies s = L²/(8R) + s²/(2R); `track_radius`, `sagitta_example`: worked numbers.
* `lambda_mass`: the two-track example gives an invariant mass within 1 MeV of the Λ mass, and `kaon_rejected`: the same tracks read as two pions
  do not give the K⁰ mass (497.6 MeV).

**Experimental axiom**: the mass of the Ω⁻ from its first bubble-chamber photograph, 1686 ± 12 MeV, the published bar of V. E. Barnes et al.,
Phys. Rev. Lett. 12 (1964) 204. `omega_within_error_bar`: the equal-step rule applied to today's masses 1382.8 (Σ*⁺) and 1531.8 (Ξ*⁰) falls in the bar.
`no_new_step_excluded`: a mass equal to that of the Ξ* does not. (Today's value, 1672.45 MeV, lies slightly below the 1964 bar: `modern_outside_error_bar`.)

**Not checked:** the thermodynamics of superheated hydrogen, ionisation, discovery claims.
-/

namespace WikiPhysics.BubbleChamber

noncomputable section

theorem critical_radius (σ p : ℝ) (hp : p ≠ 0) :
    HasDerivAt (fun r : ℝ => 4 * Real.pi * σ * r ^ 2 - 4 / 3 * Real.pi * p * r ^ 3) 0 (2 * σ / p) := by
  have h1 := ((hasDerivAt_pow 2 (2 * σ / p)).const_mul (4 * Real.pi * σ)).sub
    ((hasDerivAt_pow 3 (2 * σ / p)).const_mul (4 / 3 * Real.pi * p))
  convert h1 using 1
  have : p * (2 * σ / p) = 2 * σ := by field_simp
  push_cast
  linear_combination (4 * Real.pi * (2 * σ / p)) * this

theorem critical_work (σ p : ℝ) (hp : p ≠ 0) :
    4 * Real.pi * σ * (2 * σ / p) ^ 2 - 4 / 3 * Real.pi * p * (2 * σ / p) ^ 3 = 16 * Real.pi * σ ^ 3 / (3 * p ^ 2) := by
  first | (field_simp; ring1) | (field_simp; norm_num; ring1) | (field_simp; norm_num)

theorem sagitta (R L s : ℝ) (hR : R ≠ 0) (h : (R - s) ^ 2 + (L / 2) ^ 2 = R ^ 2) : s = L ^ 2 / (8 * R) + s ^ 2 / (2 * R) := by
  have e1 : L ^ 2 / (8 * R) + s ^ 2 / (2 * R) = (L ^ 2 / 4 + s ^ 2) / (2 * R) := by
    first | (field_simp; ring1) | (field_simp; norm_num; ring1)
  rw [e1, eq_div_iff (mul_ne_zero two_ne_zero hR)]
  linear_combination -h

/-- R = p/(0.299792458 B) in metres for p in GeV/c and B in tesla -/
theorem track_radius : |1 / (0.299792458 * 1.7) - (1.962 : ℝ)| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem sagitta_example : |0.5 ^ 2 / (8 * 1.962) - (0.0159 : ℝ)| < 0.0001 := by rw [abs_lt]; constructor <;> norm_num

/-- energies 1.85482 and 0.33088 GeV, |p₁| = 1.6, |p₂| = 0.3, cos 23.18° = 0.91927 -/
theorem lambda_mass : |(1.85482 + 0.33088) ^ 2 - (1.6 ^ 2 + 0.3 ^ 2 + 2 * 1.6 * 0.3 * 0.91927) - (1.1157 : ℝ) ^ 2| < 0.002 := by
  rw [abs_lt]; constructor <;> norm_num

/-- read as two pions: energies 1.60608 and 0.33088 -/
theorem kaon_rejected : (1.60608 + 0.33088 : ℝ) ^ 2 - (1.6 ^ 2 + 0.3 ^ 2 + 2 * 1.6 * 0.3 * 0.91927) < 0.47 ^ 2 := by norm_num

axiom m_omega_1964 : ℝ
/-- MeV; published bar -/
axiom m_omega_1964_bar : (pm 1686 12).mem m_omega_1964

theorem omega_within_error_bar : (pm 1686 12).mem (1531.8 + (1531.8 - 1382.8)) := by constructor <;> norm_num [pm]

theorem no_new_step_excluded : (1531.8 : ℝ) < m_omega_1964 := by
  obtain ⟨a, _⟩ := m_omega_1964_bar
  exact lt_of_lt_of_le (by norm_num) a

theorem modern_outside_error_bar : (1672.45 : ℝ) < m_omega_1964 := by
  obtain ⟨a, _⟩ := m_omega_1964_bar
  exact lt_of_lt_of_le (by norm_num) a

end

end WikiPhysics.BubbleChamber
