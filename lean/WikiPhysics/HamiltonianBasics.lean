import WikiPhysics.Basic

/-!
# Hamiltonian — המילטוניאן

* `oscillator_conserved`, `pendulum_conserved`: dH/dt = 0 along any solution of Hamilton's equations.
* `energy_is_H`: p q̇ − (T − V) = T + V when T = a q̇²/2; `bead`: H and the energy of the bead on a rotating rod differ by m ω² r².
* `spring_numbers`, `separatrix`.
* `kepler_circular`: p_φ² = G M m² r gives φ̇² r³ = G M; `year_within_error_bar`.
* `lorentz_force_y`: the y component of the magnetic force from H.
* `euler_grows`, `symplectic_invariant`; `adiabatic_example`; `angular_momentum_bracket`.

**Experimental axiom.** The sidereal year 365.25636 d. **The bar ±0.0015 d is ours**: it covers the neglected mass of the
Earth (0.0005 d) and the perturbations by the other planets.
GM of the Sun = 1.32712440018e20 m³/s² and the semi-major axis 1.49598023e11 m are used as given (from memory).

**Not proved here:** Liouville's theorem in general, KAM, and adiabatic invariance.
-/

namespace WikiPhysics.HamiltonianBasics

noncomputable section

/-- days -/
axiom year : ℝ
axiom year_bar : (pm 365.25636 0.0015).mem year

theorem oscillator_conserved (m k : ℝ) (hm : m ≠ 0) (q p : ℝ → ℝ) (hq : ∀ t, HasDerivAt q (p t / m) t) (hp : ∀ t, HasDerivAt p (-(k * q t)) t) (t : ℝ) :
    HasDerivAt (fun s => p s * p s / (2 * m) + k / 2 * (q s * q s)) 0 t := by
  have h := (((hp t).mul (hp t)).div_const (2 * m)).add (((hq t).mul (hq t)).const_mul (k / 2))
  convert h using 1
  field_simp
  ring

theorem pendulum_conserved (q p : ℝ → ℝ) (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (-(Real.sin (q t))) t) (t : ℝ) :
    HasDerivAt (fun s => p s * p s / 2 - Real.cos (q s)) 0 t := by
  have h := (((hp t).mul (hp t)).div_const 2).sub ((hq t).cos)
  convert h using 1
  ring

theorem energy_is_H (a v V : ℝ) : (a * v) * v - (a * v ^ 2 / 2 - V) = a * v ^ 2 / 2 + V := by ring

theorem bead (m w r v : ℝ) : (m * v) * v - (m * (v ^ 2 + w ^ 2 * r ^ 2) / 2) = m * v ^ 2 / 2 - m * w ^ 2 * r ^ 2 / 2 ∧
    (m * (v ^ 2 + w ^ 2 * r ^ 2) / 2) - (m * v ^ 2 / 2 - m * w ^ 2 * r ^ 2 / 2) = m * w ^ 2 * r ^ 2 := by
  constructor <;> ring

/-- k = 8, m = 1/2: ω = 4, H = 0.04, p_max = 0.2, and area/π = q p = 2 H/ω -/
theorem spring_numbers : (4 : ℝ) ^ 2 = 8 / 0.5 ∧ (8 : ℝ) * 0.1 ^ 2 / 2 = 0.04 ∧ (0.2 : ℝ) ^ 2 / (2 * 0.5) = 0.04 ∧ (0.1 : ℝ) * 0.2 = 2 * 0.04 / 4 := by norm_num

theorem separatrix : (6.26 : ℝ) ^ 2 < 4 * 9.8 ∧ (4 : ℝ) * 9.8 < 6.27 ^ 2 := by norm_num

theorem kepler_circular (GM m r P w : ℝ) (hm : m ≠ 0) (hr : r ≠ 0) (h : P ^ 2 = GM * m ^ 2 * r) (hw : w * (m * r ^ 2) = P) : w ^ 2 * r ^ 3 = GM := by
  have h1 : (m ^ 2 * r) * (w ^ 2 * r ^ 3 - GM) = 0 := by
    have : (w * (m * r ^ 2)) ^ 2 = GM * m ^ 2 * r := by rw [hw, h]
    linear_combination this
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 (mul_ne_zero (pow_ne_zero 2 hm) hr)
  · linarith

/-- 4 π² r³ / GM in s² -/
def yearSq : ℝ := 4 * Real.pi ^ 2 * (1.49598023e11 ^ 3 / 1.32712440018e20)

theorem yearSq_bounds : (365.2571 * 86400 : ℝ) ^ 2 < yearSq ∧ yearSq < (365.2577 * 86400 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have c1 : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by gcongr
  have c2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by gcongr
  unfold yearSq
  constructor
  · calc (365.2571 * 86400 : ℝ) ^ 2 < 4 * 3.141592 ^ 2 * (1.49598023e11 ^ 3 / 1.32712440018e20) := by norm_num
      _ < 4 * Real.pi ^ 2 * (1.49598023e11 ^ 3 / 1.32712440018e20) := by
        apply mul_lt_mul_of_pos_right _ (by norm_num); linarith
  · calc 4 * Real.pi ^ 2 * (1.49598023e11 ^ 3 / 1.32712440018e20) < 4 * 3.141593 ^ 2 * (1.49598023e11 ^ 3 / 1.32712440018e20) := by
          apply mul_lt_mul_of_pos_right _ (by norm_num); linarith
      _ < (365.2577 * 86400 : ℝ) ^ 2 := by norm_num

theorem year_value : (365.2571 : ℝ) < Real.sqrt yearSq / 86400 ∧ Real.sqrt yearSq / 86400 < 365.2577 := by
  obtain ⟨a, b⟩ := yearSq_bounds
  have h1 : (365.2571 * 86400 : ℝ) < Real.sqrt yearSq := by
    rw [Real.lt_sqrt (by norm_num)]; exact a
  have h2 : Real.sqrt yearSq < (365.2577 * 86400 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; exact b
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; exact h1
  · rw [div_lt_iff₀ (by norm_num)]; exact h2

theorem year_within_error_bar : (pm 365.25636 0.0015).mem (Real.sqrt yearSq / 86400) := by
  obtain ⟨a, b⟩ := year_value
  constructor
  · show (365.25636 : ℝ) - 0.0015 ≤ _; linarith
  · show _ ≤ (365.25636 : ℝ) + 0.0015; linarith

theorem year_difference : |Real.sqrt yearSq / 86400 - year| < 0.003 := by
  obtain ⟨a, b⟩ := year_value
  obtain ⟨c1, c2⟩ := year_bar
  dsimp only [pm] at c1 c2
  rw [abs_lt]; constructor <;> linarith

theorem atwood : ((3 : ℝ) - 2) / (3 + 2) * 9.8 = 1.96 := by norm_num

/-- v_x = p_x/m and v_y = (p_y − q B x)/m; ṗ_x = q B v_y, ṗ_y = 0, ẋ = v_x -/
theorem lorentz_force_y (m q B py : ℝ) (x : ℝ → ℝ) (vx t : ℝ) (hx : HasDerivAt x vx t) :
    HasDerivAt (fun s => (py - q * B * x s) / m) (-(q * B * vx) / m) t := by
  have h := ((hx.const_mul (q * B)).const_sub py).div_const m
  convert h using 1

theorem euler_grows (q p h : ℝ) : (q + h * p) ^ 2 + (p - h * q) ^ 2 = (1 + h ^ 2) * (q ^ 2 + p ^ 2) := by ring

theorem euler_hundred : (1.35 : ℝ) < 0.5 * (1 + 0.1 ^ 2) ^ 100 ∧ (0.5 : ℝ) * (1 + 0.1 ^ 2) ^ 100 < 1.36 := by
  constructor <;> norm_num

/-- p' = p − h q, q' = q + h p' -/
theorem symplectic_invariant (q p h : ℝ) :
    (q + h * (p - h * q)) ^ 2 - h * (q + h * (p - h * q)) * (p - h * q) + (p - h * q) ^ 2 = q ^ 2 - h * q * p + p ^ 2 := by ring

theorem symplectic_det (h : ℝ) : (1 - h ^ 2) * 1 - h * (-h) = 1 := by ring

/-- length to a quarter: ω² = g/ℓ grows by 4, so ω and E = J ω double -/
theorem adiabatic_example (g l : ℝ) (hl : l ≠ 0) : g / (l / 4) = 2 ^ 2 * (g / l) := by
  first | (field_simp; done) | (field_simp; ring1)

theorem angular_momentum_bracket (x y px py : ℝ) : (-py) * (-x) - y * px = x * py - y * px := by ring

end

end WikiPhysics.HamiltonianBasics
