import WikiPhysics.Basic

/-!
# Nuclear spin (ספין גרעיני)

Measured values (CODATA 2022, nuclear magnetons), as axioms with the published one-sigma bars:
`μ_p = 2.79284734463(82)`, `μ_n = −1.91304276(45)`, `μ_d = 0.8574382335(22)`.

* The pure s-wave deuteron, `μ_p + μ_n`, is **outside** the measured value; the d-wave share that
  removes the difference is 3.9 % (the formula for `μ_d(P)` is taken as given).
* Counting of symmetric and antisymmetric spin states of two equal nuclei; the parity argument
  against 14 protons + 7 electrons in nitrogen-14.
* Proton resonance at 1.5 T and thermal polarisation; hyperfine interval rule and caesium.
The shell-model assignments and the oxygen-17 moment (−1.894, from tables) are only compared numerically.
-/

namespace WikiPhysics.NuclearSpin

open Real

noncomputable section

/-! ## Deuteron -/

axiom mu_p : ℝ
axiom mu_p_bar : (pm 2.79284734463 0.00000000082).mem mu_p
axiom mu_n : ℝ
axiom mu_n_bar : (pm (-1.91304276) 0.00000045).mem mu_n
axiom mu_d : ℝ
axiom mu_d_bar : (pm 0.8574382335 0.0000000022).mem mu_d

theorem sum_moments : 0.8798 < mu_p + mu_n ∧ mu_p + mu_n < 0.8799 := by
  have h1 := mu_p_bar.1; have h2 := mu_p_bar.2
  have h3 := mu_n_bar.1; have h4 := mu_n_bar.2
  norm_num at h1 h2 h3 h4
  constructor <;> linarith

/-- an s-wave deuteron contradicts the measurement -/
theorem s_wave_outside_error_bar : mu_d + 0.022 < mu_p + mu_n := by
  have h := sum_moments.1
  have h2 := mu_d_bar.2
  norm_num at h2
  linarith

def moment (P : ℝ) : ℝ := (mu_p + mu_n) - 3 / 2 * P * ((mu_p + mu_n) - 1 / 2)
/-- the d-wave probability lies between 3.8 % and 4.1 % -/
theorem d_wave (P : ℝ) (h : moment P = mu_d) : 0.038 < P ∧ P < 0.041 := by
  have hs := sum_moments
  have h1 := mu_d_bar.1; have h2 := mu_d_bar.2
  norm_num at h1 h2
  unfold moment at h
  set s := mu_p + mu_n with hsdef
  have hk : 0 < s - 1 / 2 := by linarith [hs.1]
  constructor
  · by_contra hc
    push_neg at hc
    nlinarith [hs.1, hs.2, mul_le_mul_of_nonneg_right hc hk.le]
  · by_contra hc
    push_neg at hc
    nlinarith [hs.1, hs.2, mul_le_mul_of_nonneg_right hc hk.le]

theorem oxygen17 : |((-1.913 : ℝ) - (-1.894)) / (-1.894)| < 0.011 := by
  rw [abs_lt]; constructor <;> norm_num

/-! ## Counting -/

/-- symmetric + antisymmetric = all, with `n = 2I+1` -/
theorem count_total (I : ℝ) : (2 * I + 1) * (I + 1) + (2 * I + 1) * I = (2 * I + 1) ^ 2 := by ring
theorem count_symmetric (I : ℝ) : (2 * I + 1) + (2 * I + 1) * (2 * I) / 2 = (2 * I + 1) * (I + 1) := by ring
def ratio (I : ℝ) : ℝ := (I + 1) / I
theorem hydrogen_ratio : ratio (1 / 2) = 3 := by unfold ratio; norm_num
theorem nitrogen_ratio : ratio 1 = 2 := by unfold ratio; norm_num
/-- the measured ratio 2 fixes the spin -/
theorem spin_from_ratio (I : ℝ) (hI : 0 < I) (h : ratio I = 2) : I = 1 := by
  unfold ratio at h
  rw [div_eq_iff hI.ne'] at h
  linarith
/-- 14 protons and 7 electrons are an odd number of spin-½ particles; 7 + 7 nucleons are even -/
theorem nitrogen_parity : Odd (14 + 7) ∧ Even (7 + 7) := by decide

/-! ## Size and direction -/

theorem caesium_length : (3.96 : ℝ) ^ 2 < 3.5 * 4.5 ∧ (3.5 * 4.5 : ℝ) < 3.98 ^ 2 := by constructor <;> norm_num
theorem kR : |(0.1 : ℝ) * 6 / 197.3 - 0.00304| < 0.00001 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Magnetic resonance at 1.5 T -/

def muN : ℝ := 5.0507837e-27
def nu (B : ℝ) : ℝ := 5.5857 * muN * B / h
theorem proton_frequency : |nu 1.5 / 1e6 - 63.87| < 0.01 := by
  unfold nu muN h; rw [abs_lt]; constructor <;> norm_num
theorem boltzmann_ratio : |h * nu 1.5 / (kB * 310) - 9.89e-6| < 0.01e-6 := by
  unfold nu muN h kB; rw [abs_lt]; constructor <;> norm_num
theorem protons_per_ml : |2 / 18.015 * NA - 6.69e22| < 0.01e22 := by
  unfold NA; rw [abs_lt]; constructor <;> norm_num
theorem excess : |(4.94e-6 : ℝ) * 6.69e22 - 3.3e17| < 0.01e17 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Hyperfine structure -/

def EF (A I J F : ℝ) : ℝ := A / 2 * (F * (F + 1) - I * (I + 1) - J * (J + 1))
theorem interval (A I : ℝ) : EF A I (1 / 2) (I + 1 / 2) - EF A I (1 / 2) (I - 1 / 2) = A * (I + 1 / 2) := by
  unfold EF; ring
theorem caesium (A : ℝ) (h : A * (7 / 2 + 1 / 2) = 9192631770) : |A / 1e6 - 2298.16| < 0.01 := by
  have : A = 2298157942.5 := by linarith
  rw [this, abs_lt]; constructor <;> norm_num

end

end WikiPhysics.NuclearSpin
