import Mathlib

/-!
# Physical quantity — גודל פיזיקלי

* `Dim`: a dimension as a triple of integer exponents (M, L, T); `energy_dims`: ½mv², mgh and pV have the same one.
* `unit_change`: (value·s)·(unit/s) = value·unit: a quantity does not depend on the unit.
* `pendulum_exponents`: the only exponents with [t] = Mᵃ Lᵇ (L T⁻²)ᶜ are a = 0, b = 1/2, c = −1/2.
* `blast_exponents`: the only product ρᵃ Rᵇ tᶜ with the dimension of energy is ρ R⁵ t⁻².
* `trinity`: the estimate ρR⁵/t² is 17.7–17.8 kt.
* `trinity_bare_estimate_excluded`: against the modern yield (axiom 24.8 ± 2 kt, published bar) the bare estimate, with
  numerical prefactor 1, lies outside the bar; `trinity_within_factor_two`: it is right within a factor of two.
* `density_error`: √(1² + 2²) per cent of 8.00 is 0.17–0.18.
* `conversions`: 90 km/h = 25 m/s and 1 g/cm³ = 1000 kg/m³.

The radius of 130 m at 25 ms and the modern yield are literature values quoted from memory.
* `planck_exponents`: the exponents of ħ, G, c for a length are uniquely 1/2, 1/2, −3/2; `planck_length`: its square.
* `fuel`, `celsius_ratio`, `pendulum_error`, `ship_model`, `breathing`: the added worked examples.
-/

namespace WikiPhysics.PhysicalQuantityBasics

/-- exponents of mass, length and time -/
abbrev Dim := ℤ × ℤ × ℤ
def mass : Dim := (1, 0, 0)
def length : Dim := (0, 1, 0)
def time : Dim := (0, 0, 1)
def speed : Dim := length - time
def accel : Dim := length - time - time
def pressure : Dim := mass + accel - length - length
def volume : Dim := length + length + length

theorem energy_dims : mass + speed + speed = mass + accel + length ∧ mass + accel + length = pressure + volume := by
  decide

theorem unit_change (v u s : ℝ) (hs : s ≠ 0) : (v * s) * (u / s) = v * u := by
  first | (field_simp; done) | (field_simp; ring)

theorem pendulum_exponents (a b c : ℝ) (hM : a = 0) (hL : b + c = 0) (hT : -2 * c = 1) :
    a = 0 ∧ b = 1 / 2 ∧ c = -1 / 2 := by
  refine ⟨hM, by linarith, by linarith⟩

theorem blast_exponents (a b c : ℝ) (hM : a = 1) (hL : -3 * a + b = 2) (hT : c = -2) :
    a = 1 ∧ b = 5 ∧ c = -2 := by
  refine ⟨hM, by linarith, hT⟩

noncomputable section

/-- bare estimate of the Trinity yield, kilotons -/
def trinityKt : ℝ := 1.25 * 130 ^ 5 / 0.025 ^ 2 / 4.184e12

theorem trinity : 17.7 < trinityKt ∧ trinityKt < 17.8 := by
  unfold trinityKt; constructor <;> norm_num

axiom modernYield : ℝ
axiom modernYield_bar : |modernYield - 24.8| ≤ 2

theorem trinity_bare_estimate_excluded : 2 < |trinityKt - modernYield| := by
  have h := abs_le.mp modernYield_bar
  have h2 := trinity.2
  rw [lt_abs]
  right
  linarith [h.1]

theorem trinity_within_factor_two : trinityKt < modernYield ∧ modernYield < 2 * trinityKt := by
  have h := abs_le.mp modernYield_bar
  obtain ⟨h1, h2⟩ := trinity
  constructor <;> linarith [h.1, h.2]

theorem density_error :
    (0.17 : ℝ) < 8 * (Real.sqrt 5 / 100) ∧ 8 * (Real.sqrt 5 / 100) < 0.18 := by
  have s1 : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 5 < 2.237 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem conversions : (90 : ℝ) * 1000 / 3600 = 25 ∧ (1e-3 : ℝ) / (1e-2) ^ 3 = 1000 ∧ (200 : ℝ) / 25 = 8 := by norm_num

theorem planck_exponents (a b d : ℝ) (hM : a - b = 0) (hL : 2 * a + 3 * b + d = 1) (hT : -a - 2 * b - d = 0) :
    a = 1 / 2 ∧ b = 1 / 2 ∧ d = -3 / 2 := by
  refine ⟨by linarith, by linarith, by linarith⟩

theorem planck_length : (1.616e-35 : ℝ) ^ 2 < 1.0545718e-34 * 6.6743e-11 / 299792458 ^ 3 ∧
    (1.0545718e-34 : ℝ) * 6.6743e-11 / 299792458 ^ 3 < 1.617e-35 ^ 2 := by constructor <;> norm_num

theorem fuel : (6e-3 : ℝ) / 1e5 = 0.06 * 1e-6 := by norm_num

theorem celsius_ratio : (1.035 : ℝ) < 293.15 / 283.15 ∧ (293.15 : ℝ) / 283.15 < 1.036 := by constructor <;> norm_num

theorem pendulum_error : (0.0053 : ℝ) ^ 2 < 0.002 ^ 2 + (2 * (0.005 / 2.006)) ^ 2 ∧
    (0.002 : ℝ) ^ 2 + (2 * (0.005 / 2.006)) ^ 2 < 0.0054 ^ 2 := by constructor <;> norm_num

theorem ship_model : (10 : ℝ) / 5 = 2 ∧ (5 : ℝ) ^ 2 = 25 := by constructor <;> norm_num

theorem breathing : (0.5 : ℝ) * 15 * 1440 = 10800 := by norm_num

end

end WikiPhysics.PhysicalQuantityBasics
