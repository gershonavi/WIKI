import WikiPhysics.Basic

/-!
# MKS units (יחידות MKS)

* CGS → MKS: 1 erg = 1 g·cm²/s² = 10⁻⁷ J; 1 dyne = 10⁻⁵ N.
* EMU: abvolt = erg/abcoulomb = 10⁻⁷ J / 10 C = 10⁻⁸ V; abohm = 10⁻⁹ Ω — the practical units
  are awkward powers of ten in CGS, but exactly 1 in MKS (Giorgi's observation).
* Dimensions as exponent vectors (kg, m, s, A): farad, ohm, siemens, weber, tesla, henry.
* Ampère's 1948 definition: μ₀/(2π) · 1 A · 1 A / 1 m = 2 × 10⁻⁷ N/m with μ₀ = 4π × 10⁻⁷.
* ε₀ = 1/(μ₀c²) between 8.854 and 8.855 × 10⁻¹².
* International units (1908) → absolute MKS units (1948): Ω_int = 1.00049 Ω, V_int = 1.00034 V,
  A_int = 0.99985 A — consistent with Ohm's law (0.99985 × 1.00049 ≈ 1.00034), and the
  hypothesis "international ohm = absolute ohm" is excluded.
-/

namespace WikiPhysics.MKSUnits

open Real

theorem erg_in_joule : (1e-3 : ℝ) * (1e-2) ^ 2 = 1e-7 := by norm_num
theorem dyne_in_newton : (1e-3 : ℝ) * 1e-2 = 1e-5 := by norm_num

/-- abcoulomb = 10 C, so abvolt = 10⁻⁷ J / 10 C. -/
theorem abvolt : (1e-7 : ℝ) / 10 = 1e-8 := by norm_num
/-- abohm = abvolt / abampere = 10⁻⁸ V / 10 A. -/
theorem abohm : (1e-8 : ℝ) / 10 = 1e-9 := by norm_num

/-! ## Dimensional bookkeeping: exponents of (kg, m, s, A) -/

def sub (a b : List ℤ) : List ℤ := List.zipWith (· - ·) a b
def add (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b

def joule : List ℤ := [1, 2, -2, 0]
def watt : List ℤ := [1, 2, -3, 0]
def ampere : List ℤ := [0, 0, 0, 1]
def second : List ℤ := [0, 0, 1, 0]
def coulomb : List ℤ := add second ampere
def volt : List ℤ := sub watt ampere
def ohm : List ℤ := sub volt ampere
def farad : List ℤ := sub coulomb volt
def weber : List ℤ := add volt second
def tesla : List ℤ := sub weber [0, 2, 0, 0]
def henry : List ℤ := sub weber ampere

theorem volt_dim : volt = [1, 2, -3, -1] := by decide
theorem ohm_dim : ohm = [1, 2, -3, -2] := by decide
theorem farad_dim : farad = [-1, -2, 4, 2] := by decide
theorem siemens_dim : sub [0, 0, 0, 0] ohm = [-1, -2, 3, 2] := by decide
theorem weber_dim : weber = [1, 2, -2, -1] := by decide
theorem tesla_dim : tesla = [1, 0, -2, -1] := by decide
theorem henry_dim : henry = [1, 2, -2, -2] := by decide
/-- Volt × coulomb = joule. -/
theorem volt_coulomb : add volt coulomb = joule := by decide

/-! ## Rationalized constants -/

theorem ampere_force : 4 * π * 1e-7 / (2 * π) * 1 * 1 / 1 = (2e-7 : ℝ) := by
  have : π ≠ 0 := Real.pi_ne_zero
  field_simp; ring

theorem epsilon0 : 8.854e-12 < 1 / (4 * π * 1e-7 * c ^ 2) ∧ 1 / (4 * π * 1e-7 * c ^ 2) < 8.855e-12 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold c
  have hp : 0 < 4 * π * 1e-7 * (299792458 : ℝ) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-! ## International → absolute units (1948) -/

axiom ohm_int : ℝ
axiom ohm_int_bar : (pm 1.00049 0.00002).mem ohm_int

theorem ohms_law_consistent : (pm 1.00034 0.00002).mem (0.99985 * 1.00049) := by
  unfold Bar.mem pm; norm_num

theorem international_equals_absolute_excluded : ¬ (pm 1.00049 0.00002).mem 1 := by
  unfold Bar.mem pm; norm_num

end WikiPhysics.MKSUnits
