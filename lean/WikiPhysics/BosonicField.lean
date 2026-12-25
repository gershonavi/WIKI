import WikiPhysics.Basic

/-!
# Bosonic field (שדה בוזוני)

Experimental inputs (axioms):
* COBE/FIRAS (Fixsen et al. 1996, ApJ 473, 576): the dimensionless chemical
  potential of the cosmic microwave background photons, `|μ|/kT < 9 × 10⁻⁵` (95% CL),
  written as the bar `[−9e-5, 9e-5]`;
* the λ point of liquid helium-4, `T_λ = 2.1768 K`, with **our** bar ±0.0005 K.

Checks:
* `firas_within_error_bar`: a free bosonic photon field in thermal equilibrium has
  `μ = 0` (photon number is not conserved), which lies in the FIRAS bar;
* exact: the Bose–Einstein geometric series `(1 − q) · Σ_{n<N} qⁿ = 1 − q^N` and the
  mean occupation identity `q/(1 − q) = 1/(q⁻¹ − 1)`;
* `ideal_gas_misses_lambda`: the ideal-Bose-gas estimate for helium-4 at
  146.2 kg/m³ satisfies `T_c³ > 27`, so `T_c > 3 K` and it lies **outside** the λ-point
  bar — stated honestly: the ideal gas gets the order of magnitude, the interactions
  shift it by about 1 K. Inputs: `ζ(3/2) < 2.613`, π < 3.1416, the helium-4 mass
  `4.002602 u` with `u = 1.66053906660e-27 kg` (taken as inputs);
* the Fock-space norm `⟨0|a²(a†)²|0⟩ = 2` is checked in its algebraic form: with
  `a a† = a† a + 1` acting on number states, `(n+1)(n+2)` at `n = 0` is 2.
-/

namespace WikiPhysics.BosonicField

open WikiPhysics

def firas_bar : Bar := ⟨-9e-5, 9e-5⟩
/-- Theory: free photon field in equilibrium. -/
def mu_theory : ℝ := 0

theorem firas_within_error_bar : firas_bar.mem mu_theory := by
  constructor <;> norm_num [firas_bar, mu_theory]

def lambda_bar : Bar := pm 2.1768 0.0005
axiom T_lambda : ℝ
axiom T_lambda_in : lambda_bar.mem T_lambda

theorem geom (q : ℝ) (N : ℕ) : (1 - q) * (Finset.range N).sum (fun n => q ^ n) = 1 - q ^ N := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem occupation (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : q / (1 - q) = 1 / (q⁻¹ - 1) := by
  have hq : q ≠ 0 := ne_of_gt h0
  have h2 : 1 - q ≠ 0 := by linarith
  have h3 : q⁻¹ - 1 ≠ 0 := by
    rw [sub_ne_zero]; intro h; rw [inv_eq_one] at h; linarith
  field_simp

theorem fock_norm : ((0:ℕ) + 1) * ((0:ℕ) + 2) = 2 := by norm_num

/-- Helium-4 atomic mass. -/
def mHe : ℝ := 4.002602 * 1.66053906660e-27

/-- `T_c³ = h⁶ ρ² / (8 π³ m⁵ k_B³ ζ²)` for an ideal Bose gas of density ρ. -/
theorem ideal_gas_misses_lambda (Tc z : ℝ) (hT : 0 < Tc) (hz0 : 0 < z) (hz : z < 2.613)
    (hTc : Tc ^ 3 = h ^ 6 * 146.2 ^ 2 / (8 * Real.pi ^ 3 * mHe ^ 5 * kB ^ 3 * z ^ 2)) :
    3 < Tc ∧ ¬ lambda_bar.mem Tc := by
  have hp := Real.pi_lt_d4
  have hp0 := Real.pi_pos
  have hden : 0 < 8 * Real.pi ^ 3 * mHe ^ 5 * kB ^ 3 * z ^ 2 := by
    unfold mHe kB; positivity
  have hpi3 : Real.pi ^ 3 < 3.1416 ^ 3 := by
    exact pow_lt_pow_left₀ hp (le_of_lt hp0) (by norm_num)
  have hz2 : z ^ 2 < 2.613 ^ 2 := pow_lt_pow_left₀ hz (le_of_lt hz0) (by norm_num)
  have hden2 : 8 * Real.pi ^ 3 * mHe ^ 5 * kB ^ 3 * z ^ 2 <
      8 * 3.1416 ^ 3 * mHe ^ 5 * kB ^ 3 * 2.613 ^ 2 := by
    have hm : 0 < mHe ^ 5 * kB ^ 3 := by unfold mHe kB; positivity
    have : Real.pi ^ 3 * z ^ 2 < 3.1416 ^ 3 * 2.613 ^ 2 := by
      have := mul_lt_mul'' hpi3 hz2 (by positivity) (by positivity)
      exact this
    nlinarith
  have key : (27:ℝ) < Tc ^ 3 := by
    rw [hTc, lt_div_iff₀ hden]
    have : (27:ℝ) * (8 * 3.1416 ^ 3 * mHe ^ 5 * kB ^ 3 * 2.613 ^ 2) < h ^ 6 * 146.2 ^ 2 := by
      unfold mHe kB h; norm_num
    nlinarith
  have h3 : 3 < Tc := by
    by_contra hc; push_neg at hc
    have : Tc ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (le_of_lt hT) hc 3
    norm_num at this; linarith
  refine ⟨h3, ?_⟩
  intro hm; simp only [lambda_bar, pm] at hm; linarith [hm.2]

end WikiPhysics.BosonicField
