import WikiPhysics.Basic

/-!
# Periodic boundary conditions (תנאי שפה מחזוריים)

* `allowed_waves`: `e^{i k L} = 1` with `k = 2πn/L`; `translation`: the wave is periodic with period `L`;
* `surface`: 488 of the 1000 atoms of a 10×10×10 cube lie on its surface;
* `ring4`, `chain4`: the energies of four sites (ring -2, 0, 0, 2; the open chain satisfies `E⁴ - 3E² + 1 = 0`);
* `bloch_root`: a translation factor with `c^N = 1` has modulus 1;
* `ising_ring`: the partition function of three spins, by enumeration of all eight states and by the two eigenvalues;
* `minimum_image`, `wrapping`: the worked numbers of the computer rules; `diffusion`: the finite-size correction for water.

No experimental axiom: this is a calculation device. The viscosity of water (8.9e-4 Pa s) and the constant 2.837 are from memory.
Not checked: the limit -4/π, the table for 10 and 100 sites (computed numerically), the conservation laws.
* `roots_sum`: 1 + i + i² + i³ = 0. `madelung_partial`: partial sums 2, 1, 5/3 of the alternating series; `madelung_limit`: 2 ln 2 lies between 1.386 and 1.387 (the summation of the series is not proved). `box_bcc`, `box_fcc`: volume per copy at fixed nearest distance, squared to avoid roots.
-/

namespace WikiPhysics.PeriodicBoundary

noncomputable section

open Complex

theorem allowed_waves (L : ℝ) (n : ℤ) (hL : L ≠ 0) : exp (((2 * Real.pi / L * n * L : ℝ) : ℂ) * I) = 1 := by
  have e : (((2 * Real.pi / L * n * L : ℝ) : ℂ) * I) = n * (2 * Real.pi * I) := by
    have h : (2 * Real.pi / L * n * L : ℝ) = 2 * Real.pi * n := by field_simp
    rw [h]; push_cast; ring
  rw [e, exp_int_mul_two_pi_mul_I]

theorem translation (k L x : ℝ) (h : exp ((k * L : ℝ) * I) = 1) :
    exp ((k * (x + L) : ℝ) * I) = exp ((k * x : ℝ) * I) := by
  have e : ((k * (x + L) : ℝ) : ℂ) * I = (k * x : ℝ) * I + (k * L : ℝ) * I := by push_cast; ring
  rw [e, exp_add, h, mul_one]

theorem surface : 10 ^ 3 - 8 ^ 3 = 488 := by norm_num

theorem ring4 : -2 * Real.cos 0 = -2 ∧ -2 * Real.cos (Real.pi / 2) = 0 ∧ -2 * Real.cos Real.pi = 2 := by
  refine ⟨by simp, by simp, by simp⟩

/-- the open chain: levels ±(√5 ± 1)/2 -/
theorem chain4 (E : ℝ) (h : E ^ 2 = E + 1 ∨ E ^ 2 = -E + 1) : E ^ 4 - 3 * E ^ 2 + 1 = 0 := by
  rcases h with h | h
  · have : E ^ 4 = (E + 1) ^ 2 := by rw [← h]; ring
    rw [this]; linear_combination (-2) * h
  · have : E ^ 4 = (-E + 1) ^ 2 := by rw [← h]; ring
    rw [this]; linear_combination (-2) * h

theorem chain_values : (1.618 : ℝ) ^ 2 < 1.618 + 1 ∧ (1.6181 : ℝ) + 1 < 1.6181 ^ 2 := by constructor <;> norm_num

theorem bloch_root (c : ℂ) (N : ℕ) (hN : N ≠ 0) (h : c ^ N = 1) : ‖c‖ = 1 := by
  exact Complex.norm_eq_one_of_pow_eq_one h hN

/-- energy sum of a ring of three spins `±1`, as an exponent of `x = e^K`, `y = e^{-K}` -/
def bond (x y : ℝ) (a b : Bool) : ℝ := if a = b then x else y

theorem ising_enumeration (x y : ℝ) :
    ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, bond x y a b * bond x y b c * bond x y c a = 2 * x ^ 3 + 6 * (x * y ^ 2) := by
  simp [bond]
  ring

/-- the same sum from the eigenvalues `x + y = 2 cosh K` and `x - y = 2 sinh K` -/
theorem ising_ring (x y : ℝ) : (x + y) ^ 3 + (x - y) ^ 3 = 2 * x ^ 3 + 6 * (x * y ^ 2) := by ring

theorem minimum_image : (9 : ℝ) - 1 - 10 * 1 = -2 ∧ |(8 : ℝ) / 10 - 1| < 1 / 2 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem wrapping : (10.5 : ℝ) - 10 * 1 = 0.5 ∧ (-1.3 : ℝ) - 10 * (-1) = 8.7 := by constructor <;> norm_num

theorem diffusion : (2.3e-10 : ℝ) < 2.837 * 1.380649e-23 * 298 / (6 * 3.1416 * 8.9e-4 * 3e-9) ∧
    (2.837 : ℝ) * 1.380649e-23 * 298 / (6 * 3.1415 * 8.9e-4 * 3e-9) < 2.4e-10 := by constructor <;> norm_num

theorem roots_sum : (1 : ℂ) + I + I ^ 2 + I ^ 3 = 0 := by
  have h : I ^ 2 = -1 := I_sq
  have h3 : I ^ 3 = -I := by rw [pow_succ, h]; ring
  rw [h, h3]; ring

theorem madelung_partial : (2 * 1 : ℝ) = 2 ∧ (2 * (1 - 1 / 2) : ℝ) = 1 ∧ (2 * (1 - 1 / 2 + 1 / 3) : ℝ) = 5 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem madelung_limit : (1.386 : ℝ) < 2 * Real.log 2 ∧ 2 * Real.log 2 < 1.387 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith

/-- bcc: `d² = 3a²/4`, `V = a³/2`, so `V² = (16/27) d⁶` -/
theorem box_bcc (a d : ℝ) (h : d ^ 2 = 3 / 4 * a ^ 2) : (a ^ 3 / 2) ^ 2 = 16 / 27 * d ^ 6 := by
  have e : d ^ 6 = (d ^ 2) ^ 3 := by ring
  rw [e, h]; ring

/-- fcc: `d² = a²/2`, `V = a³/4`, so `V² = d⁶/2` -/
theorem box_fcc (a d : ℝ) (h : d ^ 2 = a ^ 2 / 2) : (a ^ 3 / 4) ^ 2 = d ^ 6 / 2 := by
  have e : d ^ 6 = (d ^ 2) ^ 3 := by ring
  rw [e, h]; ring

theorem box_ratio : (0.769 : ℝ) ^ 2 < 16 / 27 ∧ (16 / 27 : ℝ) < 0.770 ^ 2 ∧ (0.707 : ℝ) ^ 2 < 1 / 2 ∧ (1 / 2 : ℝ) < 0.708 ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.PeriodicBoundary
