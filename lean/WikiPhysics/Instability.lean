import WikiPhysics.Basic

/-!
# Instability

Checks for the Hebrew article "אי-יציבות":

* inverted pendulum, `θ'' = (g/L) θ`: growth rate `s = √(g/L)`; for L = 1 m it is 3.13–3.14 s⁻¹;
* discrete time: an eigenvalue 1.1 multiplies a disturbance by more than 100 in 50 steps;
* a double eigenvalue 0 (Jordan block `J`, `J² = 0`) gives `exp(tJ) = I + tJ`: linear, unbounded growth;
* Euler buckling of a 1 m steel rod (E = 200 GPa, d = 1 cm, pinned ends): `P_cr = π³Ed⁴/(64L²)`
  lies between 967 and 977 N;
* Rayleigh–Taylor, water over air: surface tension stabilises wavelengths shorter than
  `2π√(γ/(Δρ g))` = 1.69–1.72 cm;
* Kelvin–Helmholtz, air over water: the minimum wind for instability is 6.6–6.7 m/s;
* Plateau–Rayleigh: a cylinder is unstable for wavelengths longer than its circumference, i.e. length to
  diameter ratio above π; Plateau's experiments (1873) placed the limit between 3.13 and 3.18.
-/

namespace WikiPhysics.Instability

theorem pendulum_rate_sq (g L : ℝ) (hg : 0 ≤ g / L) : Real.sqrt (g / L) ^ 2 = g / L :=
  Real.sq_sqrt hg

theorem pendulum_rate : 3.13 < Real.sqrt (9.80665 / 1) ∧ Real.sqrt (9.80665 / 1) < 3.14 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem discrete_growth : (100 : ℝ) < 1.1 ^ 50 := by norm_num

def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

theorem J_sq : J * J = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

/-- Because `J² = 0`, `(I + tJ)(I + sJ) = I + (t+s)J`: the flow is `exp(tJ) = I + tJ`. -/
theorem jordan_flow (t s : ℝ) : (1 + t • J) * (1 + s • J) = 1 + (t + s) • J := by
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, J_sq, smul_zero,
    add_zero, add_smul]
  abel

/-- Euler buckling load of a pinned rod, `π² E I / L²` with `I = π d⁴ / 64`. -/
noncomputable def buckling (E d L : ℝ) : ℝ := Real.pi ^ 2 * E * (Real.pi * d ^ 4 / 64) / L ^ 2

theorem steel_rod : 967 < buckling 200e9 0.01 1 ∧ buckling 200e9 0.01 1 < 977 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have e : buckling 200e9 0.01 1 = 31.25 * Real.pi ^ 3 := by
    unfold buckling; ring
  have p1 : (3.14 : ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have p2 : Real.pi ^ 3 < (3.15 : ℝ) ^ 3 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  rw [e]
  constructor <;> nlinarith

theorem rt_cutoff :
    0.0169 < 2 * Real.pi * Real.sqrt (0.072 / (998.8 * 9.81)) ∧
      2 * Real.pi * Real.sqrt (0.072 / (998.8 * 9.81)) < 0.0172 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have s1 : (0.00270 : ℝ) < Real.sqrt (0.072 / (998.8 * 9.81)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (0.072 / (998.8 * 9.81)) < 0.00272 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

theorem kh_min_wind :
    6.6 < Real.sqrt ((1000 + 1.2) / (1000 * 1.2) * (2 * Real.sqrt (9.81 * 0.072 * 998.8))) ∧
      Real.sqrt ((1000 + 1.2) / (1000 * 1.2) * (2 * Real.sqrt (9.81 * 0.072 * 998.8))) < 6.7 := by
  have r1 : (26.5 : ℝ) < Real.sqrt (9.81 * 0.072 * 998.8) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have r2 : Real.sqrt (9.81 * 0.072 * 998.8) < 26.6 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  generalize Real.sqrt (9.81 * 0.072 * 998.8) = r at r1 r2
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- Plateau (1873): the limiting length-to-diameter ratio of a stable liquid cylinder,
measured between 3.13 and 3.18. -/
axiom plateauRatio : ℝ
axiom plateauRatio_bar : (⟨3.13, 3.18⟩ : Bar).mem plateauRatio

/-- Rayleigh's criterion: unstable when the wavelength exceeds `2πR`, i.e. length/diameter > π. -/
theorem plateau_within_error_bar : (⟨3.13, 3.18⟩ : Bar).mem Real.pi := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  simp only [Bar.mem]
  constructor <;> linarith

end WikiPhysics.Instability
