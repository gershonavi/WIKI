import WikiPhysics.Basic

/-!
# International System of Quantities (מערכת הגדלים הבינלאומית)

A dimension is a vector of seven rational exponents (length, mass, time, current, temperature, amount,
luminous intensity); products add exponents. Checked: the chain from speed to resistance, equality of the
dimensions of torque and energy, `ε₀ μ₀ c²` and the Reynolds number having dimension one, the pendulum exponents,
and the logarithmic numbers (decibels, bits, binary prefixes).

**No experimental axiom**: a system of quantities is a convention.
* `force_basis`, `speed_not_basis`: determinants of two choices of three base dimensions; `planck_length_exponents`.
* `statcoulomb`: 1 C corresponds to 2.998e9 statC (square of the number); `sprint`, `neper`, `fifth`, `levels_60_70`, `lbf_s`.
-/

namespace WikiPhysics.SystemOfQuantities

abbrev Dim := Fin 7 → ℚ

def L : Dim := ![1, 0, 0, 0, 0, 0, 0]
def M : Dim := ![0, 1, 0, 0, 0, 0, 0]
def T : Dim := ![0, 0, 1, 0, 0, 0, 0]
def I : Dim := ![0, 0, 0, 1, 0, 0, 0]

def speed : Dim := L - T
def accel : Dim := speed - T
def force : Dim := M + accel
def pressure : Dim := force - (L + L)
def energy : Dim := force + L
def torque : Dim := L + force
def power : Dim := energy - T
def voltage : Dim := power - I
def resistance : Dim := voltage - I
def charge : Dim := I + T

theorem force_dim : force = ![1, 1, -2, 0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [force, accel, speed, L, M, T] <;> norm_num
theorem pressure_dim : pressure = ![-1, 1, -2, 0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [pressure, force, accel, speed, L, M, T] <;> norm_num
theorem resistance_dim : resistance = ![2, 1, -3, -2, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [resistance, voltage, power, energy, force, accel, speed, L, M, T, I] <;> norm_num
/-- same dimension, different kind of quantity -/
theorem torque_energy : torque = energy := by unfold torque energy; exact add_comm _ _

/-- `ε₀` from Coulomb's law, `μ₀` from the force between currents: `ε₀ μ₀ c²` has dimension one -/
def eps0 : Dim := charge + charge - force - (L + L)
def mu0 : Dim := force - (I + I)
theorem light_relation : eps0 + mu0 + (speed + speed) = 0 := by
  unfold eps0 mu0 charge speed; abel
/-- Reynolds number `ρ v l/η`, with `η` = pressure × time -/
theorem reynolds : (M - (L + L + L)) + speed + L - (pressure + T) = 0 := by
  unfold pressure force accel speed; abel

/-- pendulum: `l^a g^b m^c` has the dimension of time -/
theorem pendulum (a b c : ℚ) (hL : a + b = 0) (hT : -2 * b = 1) (hM : c = 0) :
    a = 1 / 2 ∧ b = -1 / 2 ∧ c = 0 := by
  have hb : b = -1 / 2 := by linarith
  refine ⟨by linarith, hb, hM⟩

/-! ## Logarithmic quantities -/

noncomputable section

/-- a root-power quantity with factor 20 agrees with its square with factor 10 -/
theorem level_factor (x : ℝ) : 10 * (Real.log (x ^ 2) / Real.log 10) = 20 * (Real.log x / Real.log 10) := by
  rw [Real.log_pow]; push_cast; ring
/-- 1 Pa against 20 μPa: `94 dB` because `50000^20` lies near `10^94` -/
theorem one_pascal : (10 : ℝ) ^ 93 < 50000 ^ 20 ∧ (50000 : ℝ) ^ 20 < 10 ^ 94 := by constructor <;> norm_num
theorem doubling_power : (10 : ℝ) ^ 3 < 2 ^ 10 ∧ (2 : ℝ) ^ 9 < 10 ^ 3 := by constructor <;> norm_num
theorem bit_in_nats : 0.693 < Real.log 2 ∧ Real.log 2 < 0.694 := by
  have h1 := Real.log_two_gt_d9; have h2 := Real.log_two_lt_d9
  norm_num at h1 h2 ⊢
  constructor <;> linarith
theorem tebibyte : |(2 : ℝ) ^ 40 / 10 ^ 12 - 1.0995| < 0.0001 ∧ |(10 : ℝ) ^ 12 / 2 ^ 40 - 0.909| < 0.001 := by
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num

theorem force_basis : Matrix.det !![1, 0, 0; 1, 1, -2; 0, 0, (1 : ℤ)] = 1 := by
  rw [Matrix.det_fin_three]; decide
theorem speed_not_basis : Matrix.det !![1, 0, 0; 1, 0, -1; 0, 0, (1 : ℤ)] = 0 := by
  rw [Matrix.det_fin_three]; decide

theorem planck_length_exponents (a b g : ℚ) (hM : a - g = 0) (hT : -a - b - 2 * g = 0) (hL : 2 * a + b + 3 * g = 1) :
    a = 1 / 2 ∧ b = -3 / 2 ∧ g = 1 / 2 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- (1 C)²/(4πε₀) in dyn·cm² is the square of 2.998e9 -/
theorem statcoulomb : (2.997e9 : ℝ) ^ 2 < 8.98755e9 * 1e5 * 100 ^ 2 ∧ 8.98755e9 * 1e5 * 100 ^ 2 < (2.999e9 : ℝ) ^ 2 := by
  constructor <;> norm_num
theorem sprint : |(3.6 * (100 / 9.58) : ℝ) - 37.6| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem neper : |(20 / 2.302585 : ℝ) - 8.686| < 0.001 := by rw [abs_lt]; constructor <;> norm_num
/-- a pure fifth is slightly more than seven semitones: 1.5¹² > 2⁷ -/
theorem fifth : (2 : ℝ) ^ 7 < 1.5 ^ 12 ∧ (1.5 : ℝ) ^ 12 < 2 ^ 7 * 1.02 := by constructor <;> norm_num
/-- 10^6 + 10^7 = 1.1·10^7 lies between 10^7.04 and 10^7.05 (hundredth powers) -/
theorem levels_60_70 : (10 : ℝ) ^ 4 < 1.1 ^ 100 ∧ (1.1 : ℝ) ^ 100 < 10 ^ 5 := by constructor <;> norm_num
theorem lbf_s : |(0.45359237 * 9.80665 : ℝ) - 4.448| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.SystemOfQuantities
