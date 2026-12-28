import WikiPhysics.Basic

/-!
# International System of Quantities (מערכת הגדלים הבינלאומית)

A dimension is a vector of seven rational exponents (length, mass, time, current, temperature, amount,
luminous intensity); products add exponents. Checked: the chain from speed to resistance, equality of the
dimensions of torque and energy, `ε₀ μ₀ c²` and the Reynolds number having dimension one, the pendulum exponents,
and the logarithmic numbers (decibels, bits, binary prefixes).

**No experimental axiom**: a system of quantities is a convention.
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

end

end WikiPhysics.SystemOfQuantities
