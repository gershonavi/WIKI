import WikiPhysics.Basic

/-!
# Reynolds number — מספר ריינולדס

* `force_ratio`: (ρu²/L)/(μu/L²) = ρuL/μ; `time_ratio`: (L²/ν)/(L/u) = uL/ν.
* `poiseuille_profile`, `friction_factor`: the parabola solves the force balance, and f = 64/Re. `mean_velocity`: ∫ over the disc gives half the maximum.
* `stokes_velocity`: the terminal velocity; `kolmogorov`: (η/L)⁴ = Re⁻³ when η⁴ = ν³/ε and ε = u³/L.
* `hydraulic_circle`, the numbers of the article (tap, duct, model car, fog drop, rain drop, bacterium).

**Experimental axiom** (published interval): the critical point of the transition in pipe flow, 2020 < Re_c < 2060
(Mukund & Hof 2018, arXiv:1709.06372). `avila_value_within_bar`: the value 2040 of Avila et al. (Science 333 (2011) 192) lies inside;
`textbook_outside_error_bar`: the engineering value 2300 does not.

**Not checked:** the Blasius friction law (an empirical fit), the drag of a rain drop (6.5 m/s is a rounded textbook value), the table of transition values.
-/

namespace WikiPhysics.ReynoldsNumberMain

noncomputable section

theorem force_ratio (rho u L mu : ℝ) (hu : u ≠ 0) (hL : L ≠ 0) (hm : mu ≠ 0) :
    (rho * u ^ 2 / L) / (mu * u / L ^ 2) = rho * u * L / mu := by
  first | (field_simp; done) | (field_simp; ring1)

theorem time_ratio (u L nu : ℝ) (hu : u ≠ 0) (hL : L ≠ 0) (hn : nu ≠ 0) : (L ^ 2 / nu) / (L / u) = u * L / nu := by
  first | (field_simp; done) | (field_simp; ring1)

/-- u(r) = G (R² − r²)/(4μ) satisfies μ u′ = −G r/2 -/
theorem poiseuille_profile (G mu R r : ℝ) (hm : mu ≠ 0) :
    HasDerivAt (fun x => G / (4 * mu) * (R ^ 2 - x ^ 2)) (-(G * r / (2 * mu))) r := by
  have h1 : HasDerivAt (fun x : ℝ => R ^ 2 - x ^ 2) (-(2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_sub (R ^ 2)
  have h2 := h1.const_mul (G / (4 * mu))
  convert h2 using 1
  first | (field_simp; done) | (field_simp; ring1)

/-- ΔP/ℓ = 32 μ u/D² = f ρ u²/(2D) gives f = 64/Re -/
theorem friction_factor (f rho u D mu : ℝ) (hr : rho ≠ 0) (hu : u ≠ 0) (hD : D ≠ 0) (hm : mu ≠ 0)
    (h : 32 * mu * u / D ^ 2 = f * (rho * u ^ 2 / (2 * D))) : f = 64 / (rho * u * D / mu) := by
  have h1 : f = 32 * mu * u / D ^ 2 / (rho * u ^ 2 / (2 * D)) := by
    rw [h]; field_simp
  rw [h1]
  first | (field_simp; done) | (field_simp; ring1) | (field_simp; norm_num)

theorem stokes_velocity (mu r v drho g : ℝ) (hm : mu ≠ 0) (hr : r ≠ 0)
    (h : 6 * Real.pi * mu * r * v = 4 / 3 * Real.pi * r ^ 3 * drho * g) : v = 2 * drho * g * r ^ 2 / (9 * mu) := by
  have hp : Real.pi * r ≠ 0 := mul_ne_zero Real.pi_ne_zero hr
  have h1 : Real.pi * r * (9 * mu * v - 2 * drho * g * r ^ 2) = 0 := by linear_combination (3 / 2) * h
  have h2 := (mul_eq_zero.mp h1).resolve_left hp
  rw [eq_div_iff (by positivity)]
  linarith

theorem kolmogorov (eta L u nu : ℝ) (hu : u ≠ 0) (hL : L ≠ 0) (hn : nu ≠ 0) (h : eta ^ 4 = nu ^ 3 / (u ^ 3 / L)) :
    (eta / L) ^ 4 = 1 / (u * L / nu) ^ 3 := by
  rw [div_pow, h]
  first | (field_simp; done) | (field_simp; ring1)

theorem hydraulic_circle (R : ℝ) (h : R ≠ 0) : 4 * (Real.pi * R ^ 2) / (2 * Real.pi * R) = 2 * R := by
  have := Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring1) | (field_simp; norm_num)

theorem tap : (0.1 : ℝ) * 0.02 / 1e-6 = 2000 ∧ (32 : ℝ) * 1e-3 * 0.1 / 0.02 ^ 2 = 8 := by constructor <;> norm_num

theorem duct : (4 : ℝ) * 0.06 / 1 = 0.24 ∧ (4 : ℝ) * 0.24 / 1.5e-5 = 64000 := by constructor <;> norm_num

theorem model_car : (4 : ℝ) * 30 / 15 = 8 := by norm_num

theorem fog_drop : |2 * 1000 * 9.81 * (1e-5) ^ 2 / (9 * 1.81e-5) - (0.01204 : ℝ)| < 0.00001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem rain_drop_stokes_fails : (120 : ℝ) < 2 * 1000 * 9.81 * (1e-3) ^ 2 / (9 * 1.81e-5) := by norm_num

theorem bacterium_stop : (2 : ℝ) * 1000 * (1e-6) ^ 2 / (9 * 1e-3) * 30e-6 < 1e-11 := by norm_num

axiom Re_c : ℝ
/-- published interval 2020 < Re_c < 2060 -/
axiom Re_c_bar : (pm 2040 20).mem Re_c

theorem avila_value_within_bar : (pm 2040 20).mem 2040 := by constructor <;> norm_num

theorem textbook_outside_error_bar : ¬ (pm 2040 20).mem 2300 := by
  rintro ⟨_, b⟩; norm_num at b

theorem textbook_too_high : Re_c + 200 < 2300 := by
  obtain ⟨_, b⟩ := Re_c_bar
  have : Re_c ≤ (2060 : ℝ) := le_trans b (by norm_num)
  linarith

end

end WikiPhysics.ReynoldsNumberMain
