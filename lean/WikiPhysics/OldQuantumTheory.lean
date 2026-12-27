import WikiPhysics.Basic

/-!
# Old quantum theory (תורת הקוונטים הישנה)

* `∮ p dq = nh` for the oscillator (area of the ellipse), the box and the rotator.
* The adiabatic invariant of a pendulum: with `E' = −E/2l`, `E √l` is constant.
* Einstein heat capacity of diamond at 300 K, with `hν/k = 1320 K` (his fitted value, an input).
* Helium: two electrons on one circle, energy `1/r² − 2(Z−1/4)/r`, minimum `−(Z−1/4)²`.

**Experimental axiom**: ionisation energy of helium, `24.587 ± 0.001 eV`; the measured value is known far
better, and the bar is **ours** (rounding). The old theory's 28.9 eV lies **outside** it.
The 1922 figure of 20.6 eV is quoted from the literature and only compared.
-/

namespace WikiPhysics.OldQuantumTheory

open Real

noncomputable section

/-! ## Quantisation rules -/

/-- area `π A B` with `A² = 2mE`, `B² = 2E/(mω²)`: `(A B)² = (2E/ω)²` -/
theorem ellipse (m E w A B : ℝ) (hm : m ≠ 0) (hw : w ≠ 0) (hA : A ^ 2 = 2 * m * E) (hB : B ^ 2 = 2 * E / (m * w ^ 2)) :
    (A * B) ^ 2 = (2 * E / w) ^ 2 := by
  rw [mul_pow, hA, hB]; first | (field_simp; done) | (field_simp; ring)
theorem oscillator (E ν n k : ℝ) (hν : ν ≠ 0) (h : E / ν = n * k) : E = n * k * ν := by
  rwa [div_eq_iff hν] at h
theorem box (p L n k m : ℝ) (hL : L ≠ 0) (hm : m ≠ 0) (h : 2 * p * L = n * k) :
    p ^ 2 / (2 * m) = n ^ 2 * k ^ 2 / (8 * m * L ^ 2) := by
  have hp : p = n * k / (2 * L) := by field_simp; linarith
  rw [hp]; first | (field_simp; done) | (field_simp; ring)
theorem rotator_half (l : ℝ) : (l + 1 / 2) ^ 2 = l * (l + 1) + 1 / 4 := by ring

/-! ## Pendulum -/

/-- mean tension minus weight: `−θ²/4 + θ²/2 = θ²/4` -/
theorem mean_tension (mg t : ℝ) : mg * (1 - t ^ 2 / 4) + 1 / 2 * mg * t ^ 2 - mg = 1 / 4 * mg * t ^ 2 := by ring
/-- `E² l` is constant when `dE/dl = −E/(2l)` -/
theorem adiabatic (E : ℝ → ℝ) (l : ℝ) (hl : l ≠ 0) (h : HasDerivAt E (-(E l) / (2 * l)) l) :
    HasDerivAt (fun s => E s ^ 2 * s) 0 l := by
  have h1 := (h.pow 2).mul (hasDerivAt_id l)
  convert h1 using 1
  simp
  field_simp
  ring
theorem pendulum_number : (0.9 : ℝ) ^ 2 = 0.81 ∧ |(1 : ℝ) / 0.9 - 1.11| < 0.002 := by
  refine ⟨by norm_num, ?_⟩; rw [abs_lt]; constructor <;> norm_num

/-! ## Diamond -/

/-- `x²·y/(y−1)²` with `y = e^x`, evaluated for `81.4 < y < 81.5` at `x = 4.4` -/
theorem diamond (y : ℝ) (h1 : 81.4 < y) (h2 : y < 81.5) :
    6.0 < 3 * 8.314 * (4.4 ^ 2 * y / (y - 1) ^ 2) ∧ 3 * 8.314 * (4.4 ^ 2 * y / (y - 1) ^ 2) < 6.1 := by
  norm_num at h1 h2
  have hp : 0 < (y - 1) ^ 2 := by nlinarith
  have e : 3 * 8.314 * (4.4 ^ 2 * y / (y - 1) ^ 2) = 3 * 8.314 * 4.4 ^ 2 * y / (y - 1) ^ 2 := by ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ hp]; norm_num; nlinarith
  · rw [div_lt_iff₀ hp]; norm_num; nlinarith

theorem stark : |3 * (5.29177e-11 : ℝ) * 1e7 - 1.59e-3| < 0.01e-3 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Helium -/

axiom Ihe : ℝ
axiom Ihe_bar : (pm 24.587 0.001).mem Ihe
/-- energy in hartree with `u = 1/r` -/
def Ehe (Z u : ℝ) : ℝ := u ^ 2 - 2 * (Z - 1 / 4) * u
theorem energy_terms (Z u : ℝ) : Ehe Z u = 2 * (u ^ 2 / 2) - 2 * Z * u + u / 2 := by unfold Ehe; ring
theorem minimum (Z u : ℝ) : -(Z - 1 / 4) ^ 2 ≤ Ehe Z u := by unfold Ehe; nlinarith [sq_nonneg (u - (Z - 1 / 4))]
theorem at_minimum (Z : ℝ) : Ehe Z (Z - 1 / 4) = -(Z - 1 / 4) ^ 2 := by unfold Ehe; ring
/-- ionisation energy: `(7/4)² − 2` hartree -/
def Iold : ℝ := ((7 / 4) ^ 2 - 2) * 27.2114
theorem Iold_value : |Iold - 28.9| < 0.02 := by unfold Iold; rw [abs_lt]; constructor <;> norm_num
theorem old_theory_outside_error_bar : Ihe + 4 < Iold := by
  have h : Ihe ≤ (24.587 : ℝ) + 0.001 := Ihe_bar.2
  have h2 := (abs_lt.mp Iold_value).1
  norm_num at h h2; linarith
theorem model_1922_outside : 20.6 < Ihe := by
  have h : (24.587 : ℝ) - 0.001 ≤ Ihe := Ihe_bar.1
  norm_num at h ⊢; linarith

end

end WikiPhysics.OldQuantumTheory
