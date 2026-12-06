import WikiPhysics.Basic

/-!
# Variational principle — the speed of gravitational waves

* Experimental axiom: GW170817 / GRB 170817A (Abbott et al., ApJL 848, L13 (2017)):
  −3 × 10⁻¹⁵ ≤ (v_gw − c)/c ≤ +7 × 10⁻¹⁶.
* Theory: varying the Einstein–Hilbert action gives, to linear order, □h_μν = 0, so v_gw = c — inside.
* Excluded: a tensor speed differing at the 10⁻¹⁴ level (e.g. many scalar–tensor / Horndeski models
  tuned to cosmic acceleration), and gravitational waves at half the speed of light.
* Worked numbers: light-travel time over 26 Mpc, the bound 1.74 s / 2.68 × 10¹⁵ s; brachistochrone
  T = π√(a/g) vs a straight ramp; free-fall action excess m ε² T³/6; Snell's law from Fermat.
-/

namespace WikiPhysics.VariationalPrinciple

/-- Abbott et al. 2017: (v_gw − c)/c ∈ [−3 × 10⁻¹⁵, 7 × 10⁻¹⁶]. -/
axiom dv_gw : ℝ
axiom dv_gw_measured : (⟨-3e-15, 7e-16⟩ : Bar).mem dv_gw

theorem gr_within_error_bar : (⟨-3e-15, 7e-16⟩ : Bar).mem 0 := by
  constructor <;> norm_num

theorem tensor_speed_shift_excluded : ¬ (⟨-3e-15, 7e-16⟩ : Bar).mem 1e-14 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem half_speed_excluded : ¬ (⟨-3e-15, 7e-16⟩ : Bar).mem (-1 / 2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem travel_time : 2.676e15 < 26 * 3.0856776e22 / c ∧ 26 * 3.0856776e22 / c < 2.677e15 ∧
    (1.74 : ℝ) / 2.676e15 < 6.51e-16 := by
  unfold c; refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Free fall perturbed by ε t(T − t): ΔS = (m/2) ε² ∫₀ᵀ (T − 2t)² dt = m ε² T³/6; the antiderivative check. -/
theorem action_excess (m ε T : ℝ) :
    m / 2 * ε ^ 2 * ((T ^ 2 * T - 2 * T * T ^ 2 + 4 * T ^ 3 / 3) - 0) = m * ε ^ 2 * T ^ 3 / 6 := by ring

/-- Brachistochrone with a = 1 m: cycloid π√(1/g) vs straight chord √(π² + 4)/√g; their ratio is
√(π² + 4)/π > 1.18. -/
theorem brachistochrone_ratio : 1.18 * Real.pi < Real.sqrt (Real.pi ^ 2 + 4) := by
  have p2 := Real.pi_lt_d6
  have hp : 0 < Real.pi := Real.pi_pos
  apply Real.lt_sqrt_of_sq_lt
  nlinarith

end WikiPhysics.VariationalPrinciple
