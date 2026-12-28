import WikiPhysics.Basic

/-!
# Impulse — מתקף

* No experimental axiom: theorems of mechanics and worked numbers with given values.
* `impulse_momentum`: ∫F dt = Δp from F = dp/dt, for a continuous force (fundamental theorem of calculus).
* `half_sine`: the area under F₀ sin(πt/τ) is 2F₀τ/π. `billiard`: the height 2R/5. `gas_wall`: mv²/L.
* `car`, `landing`, `golf`, `ballistic`: arithmetic of the examples; masses, speeds and contact times are typical values, not measurements of ours.
-/

namespace WikiPhysics.ImpulseMechanics

noncomputable section

theorem impulse_momentum (p F : ℝ → ℝ) (t1 t2 : ℝ) (h : ∀ t, HasDerivAt p (F t) t) (hF : Continuous F) :
    ∫ t in t1..t2, F t = p t2 - p t1 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hF.intervalIntegrable t1 t2)

theorem half_sine (F0 T : ℝ) (hT : T ≠ 0) :
    ∫ t in (0 : ℝ)..T, F0 * Real.sin (Real.pi / T * t) = 2 / Real.pi * F0 * T := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc : Real.pi / T ≠ 0 := div_ne_zero hp hT
  have hd : ∀ t : ℝ, HasDerivAt (fun s => -(F0 * T / Real.pi) * Real.cos (Real.pi / T * s))
      (F0 * Real.sin (Real.pi / T * t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => Real.pi / T * s) (Real.pi / T) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi / T)
    have h2 := (h1.cos).const_mul (-(F0 * T / Real.pi))
    convert h2 using 1
    have e : F0 * T / Real.pi * (Real.pi / T) = F0 := by
      first | (field_simp; done) | (field_simp; ring)
    linear_combination (-(Real.sin (Real.pi / T * t))) * e
  have hF : Continuous (fun t : ℝ => F0 * Real.sin (Real.pi / T * t)) := by fun_prop
  rw [impulse_momentum _ _ 0 T hd hF]
  have e1 : Real.pi / T * T = Real.pi := div_mul_cancel₀ _ hT
  simp only [e1, mul_zero, Real.cos_pi, Real.cos_zero]
  ring

theorem triangle_push : (1 / 2 : ℝ) * 2 * 60 = 60 ∧ (60 : ℝ) / 12 = 5 := by constructor <;> norm_num

theorem same_impulse : (30 : ℝ) ^ 2 / (2 * 1) = 450 ∧ (30 : ℝ) ^ 2 / (2 * 10) = 45 := by constructor <;> norm_num

theorem car : |(1500 * (50 / 3.6) : ℝ) - 20833| < 1 ∧ |(1500 * (50 / 3.6) / 0.1 : ℝ) - 208333| < 1 ∧
    |(50 / 3.6 / 0.1 / 9.81 : ℝ) - 14.16| < 0.01 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem golf : |(0.0459 * 70 / 0.0005 : ℝ) - 6426| < 1 := by rw [abs_lt]; constructor <;> norm_num

/-- change of momentum when a ball bounces back with the same speed: twice the value for sticking -/
theorem bounce (m v : ℝ) : m * (-v) - m * v = 2 * (m * 0 - m * v) := by ring

theorem ballistic : |(0.01 * 400 / 2.01 : ℝ) - 1.99| < 0.001 ∧ |((0.01 * 400 / 2.01) ^ 2 / (2 * 9.81) : ℝ) - 0.2| < 0.01 := by
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem gas_wall (m v L : ℝ) (hv : v ≠ 0) (hL : L ≠ 0) : 2 * m * v / (2 * L / v) = m * v ^ 2 / L := by
  first | (field_simp; done) | (field_simp; ring)

theorem billiard (J m R h : ℝ) (hJ : J ≠ 0) (hm : m ≠ 0) (hR : R ≠ 0)
    (roll : J / m = J * h / (2 / 5 * m * R ^ 2) * R) : h = 2 / 5 * R := by
  have e : J * h / (2 / 5 * m * R ^ 2) * R = J / m * (h / (2 / 5 * R)) := by
    first | (field_simp; done) | (field_simp; ring)
  rw [e] at roll
  have hj : J / m ≠ 0 := div_ne_zero hJ hm
  have h1 : h / (2 / 5 * R) = 1 := by
    have : J / m * (h / (2 / 5 * R)) = J / m * 1 := by rw [← roll]; ring
    exact mul_left_cancel₀ hj this
  have hr : 2 / 5 * R ≠ 0 := by positivity
  rwa [div_eq_one_iff_eq hr] at h1

theorem rocket_engine : |(453 * 9.80665 : ℝ) - 4442| < 1 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.ImpulseMechanics
