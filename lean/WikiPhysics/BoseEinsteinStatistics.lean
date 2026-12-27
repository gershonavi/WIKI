import WikiPhysics.Basic

/-!
# Bose–Einstein statistics (סטטיסטיקת בוז–איינשטיין)

Checks of the derivations and worked examples of the article.

* **Counting** (stars and bars): `C(n+g-1, n)` gives 3 for two bosons in two states and
  10 for three bosons in three states; distinguishable particles give `3³ = 27`, fermions
  `C(3,3) = 1`.
* **Grand-canonical derivation**: for `0 ≤ x < 1` the partition function of one mode is the
  geometric series `∑ xⁿ = 1/(1-x)` and `∑ n xⁿ = x/(1-x)²` (both proved as `tsum` identities
  from Mathlib), so the mean occupation is `x/(1-x) = 1/(x⁻¹ - 1)`.
* **Fluctuations**: with `n̄ = x/(1-x)` and `⟨n²⟩ = x(1+x)/(1-x)²` the variance is `n̄ + n̄²`;
  the geometric distribution `(1-x)xⁿ` equals `n̄ⁿ/(1+n̄)ⁿ⁺¹`.
* **Worked numbers**: `x = 1/2` gives `n̄ = 1`, variance 2; `x = 0.9` gives `n̄ = 9`;
  the microcanonical example `g = 1000`, `e^{α+βε} = 1.25` gives 4000 (BE), 800 (MB) and
  between 444 and 445 (FD).
* **Classical limit**: helium at 300 K and 1 atm has `(n λ³)² < (10⁻⁵)²`, i.e. `n λ³ < 10⁻⁵`.
* **Planck example**: `hν/k_BT` for `ν = 6·10¹⁴ Hz`, `T = 5800 K` lies in `(4.96, 4.97)`.
* **Ideal-gas BEC temperature of liquid helium-4**: `T_c³ = (h²/(2π m k_B))³ (n/ζ(3/2))²`
  with `n = 145 kg m⁻³ / m`, `m = 6.6465·10⁻²⁷ kg` and `ζ(3/2) ≈ 2.612` (both inputs rounded,
  not derived). We prove `3.1 < T_c < 3.2` K.

**Experimental axiom**: the lambda point of helium-4 at saturated vapour pressure,
`T_λ = 2.1768 K`, with a bar of `± 0.0008 K` that is *ours* (value quoted from memory).
The ideal-gas `T_c` is **excluded** by this bar (`ideal_Tc_excluded`): liquid helium is a strongly
interacting liquid, and the article says so. We prove only that `T_λ / T_c` lies between
0.68 and 0.71. The exponential `1/(e^x - 1)` is not evaluated numerically here.
-/

namespace WikiPhysics.BoseEinsteinStatistics

open WikiPhysics

noncomputable section

/-! ## Counting -/

theorem count_bosons_2_2 : Nat.choose (2 + 2 - 1) 2 = 3 := by decide
theorem count_bosons_3_3 : Nat.choose (3 + 3 - 1) 3 = 10 := by decide
theorem count_classical_3_3 : (3 : ℕ) ^ 3 = 27 := by norm_num
theorem count_fermions_3_3 : Nat.choose 3 3 = 1 := by decide
/-- The three patterns (3,0,0), (2,1,0), (1,1,1) contribute 3 + 6 + 1 = 10. -/
theorem count_patterns : 3 + 6 + 1 = Nat.choose 5 3 := by decide

/-! ## Grand-canonical derivation -/

/-- Partition function of one bosonic mode. -/
theorem partition_function (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑' n : ℕ, x ^ n = 1 / (1 - x) := by
  rw [tsum_geometric_of_lt_one h0 h1, one_div]

/-- `∑ n xⁿ = x/(1-x)²`. -/
theorem weighted_sum (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑' n : ℕ, (n : ℝ) * x ^ n = x / (1 - x) ^ 2 := by
  have hx : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  exact tsum_coe_mul_geometric_of_norm_lt_one hx

/-- Mean occupation: ratio of the two sums equals `x/(1-x)`. -/
theorem mean_ratio (x : ℝ) (h1 : x < 1) :
    (x / (1 - x) ^ 2) / (1 / (1 - x)) = x / (1 - x) := by
  have h : (1 - x) ≠ 0 := by intro h'; linarith
  first | (field_simp; ring) | field_simp

/-- `x/(1-x) = 1/(x⁻¹ - 1)`: the Bose–Einstein form with `x = e^{-β(ε-μ)}`. -/
theorem mean_BE_form (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    x / (1 - x) = 1 / (x⁻¹ - 1) := by
  have hx : x ≠ 0 := ne_of_gt h0
  have h : (1 - x) ≠ 0 := by intro h'; linarith
  have h2 : x⁻¹ - 1 = (1 - x) / x := by first | (field_simp; ring) | field_simp
  rw [h2]
  first | (field_simp; ring) | field_simp

/-- Variance `⟨n²⟩ - n̄² = n̄ + n̄²`. -/
theorem variance (x : ℝ) (h1 : x < 1) :
    x * (1 + x) / (1 - x) ^ 2 - (x / (1 - x)) ^ 2 = x / (1 - x) + (x / (1 - x)) ^ 2 := by
  have h : (1 - x) ≠ 0 := by intro h'; linarith
  first | (field_simp; ring) | field_simp

/-- The geometric distribution in terms of the mean `m`: with `x = m/(1+m)`,
`(1 - x) xⁿ = mⁿ/(1+m)ⁿ⁺¹`. -/
theorem geometric_in_mean (m : ℝ) (hm : 0 ≤ m) (n : ℕ) :
    (1 - m / (1 + m)) * (m / (1 + m)) ^ n = m ^ n / (1 + m) ^ (n + 1) := by
  have h : (1 + m) ≠ 0 := by intro h'; linarith
  have h2 : 1 - m / (1 + m) = 1 / (1 + m) := by first | (field_simp; ring) | field_simp
  rw [h2, div_pow, pow_succ]
  first | (field_simp; ring) | field_simp | ring

/-- And the inverse map: `x/(1-x) = m` when `x = m/(1+m)`. -/
theorem mean_of_x (m : ℝ) (hm : 0 ≤ m) : (m / (1 + m)) / (1 - m / (1 + m)) = m := by
  have h : (1 + m) ≠ 0 := by intro h'; linarith
  have h2 : 1 - m / (1 + m) = 1 / (1 + m) := by first | (field_simp; ring) | field_simp
  rw [h2]
  first | (field_simp; ring) | field_simp

/-! ## Worked numbers -/

theorem example_half_mean : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
theorem example_half_variance : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
theorem example_half_Z : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
theorem example_09_mean : (0.9 : ℝ) / (1 - 0.9) = 9 := by norm_num
/-- Partial sums of `∑ n/2^{n+1}`: 0.25, 0.5, 0.6875, 0.8125, 0.890625. -/
theorem example_partial_sums :
    (1 : ℝ) / 4 + 2 / 8 + 3 / 16 + 4 / 32 = 0.8125 ∧
    (1 : ℝ) / 4 + 2 / 8 + 3 / 16 + 4 / 32 + 5 / 64 = 0.890625 := by
  constructor <;> norm_num

theorem micro_BE : (1000 : ℝ) / (1.25 - 1) = 4000 := by norm_num
theorem micro_MB : (1000 : ℝ) / 1.25 = 800 := by norm_num
theorem micro_FD : 444 < (1000 : ℝ) / (1.25 + 1) ∧ (1000 : ℝ) / (1.25 + 1) < 445 := by
  constructor <;> norm_num

/-! ## Classical limit: helium at 300 K, 1 atm -/

/-- Helium-4 atomic mass used in the article (rounded input, kg). -/
def mHe : ℝ := 6.6465e-27

/-- Number density of an ideal gas at 1 atm and 300 K. -/
def nGas : ℝ := 101325 / (kB * 300)

/-- `(n λ³)² = n² (h²/(2π m k_B T))³`. -/
def degeneracySq : ℝ := nGas ^ 2 * (h ^ 2 / (2 * Real.pi * mHe * kB * 300)) ^ 3

theorem classical_limit : degeneracySq < (1e-5) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have hp3 : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 := by gcongr
  have hpos : 0 < Real.pi ^ 3 := by positivity
  have e : degeneracySq = nGas ^ 2 * (h ^ 2 / (2 * mHe * kB * 300)) ^ 3 / Real.pi ^ 3 := by
    unfold degeneracySq
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    first | ring | (field_simp; ring) | field_simp
  rw [e, div_lt_iff₀ hpos]
  unfold nGas mHe h kB
  norm_num
  nlinarith [hp3]

/-! ## Planck example -/

def xSun : ℝ := h * 6e14 / (kB * 5800)

theorem xSun_bounds : 4.96 < xSun ∧ xSun < 4.97 := by
  unfold xSun h kB; constructor <;> norm_num

/-! ## Ideal Bose gas with the density of liquid helium-4 -/

def zeta32 : ℝ := 2.612

/-- Number density of liquid helium (145 kg/m³). -/
def nLiq : ℝ := 145 / mHe

/-- `T_c³ = (h²/(2π m k_B))³ (n/ζ(3/2))²`. -/
def Tc3 : ℝ := (h ^ 2 / (2 * Real.pi * mHe * kB)) ^ 3 * (nLiq / zeta32) ^ 2

theorem Tc3_bounds : (3.1 : ℝ) ^ 3 < Tc3 ∧ Tc3 < (3.2 : ℝ) ^ 3 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp3 : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 := by gcongr
  have hp3' : Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 := by gcongr
  have e : Tc3 = (h ^ 2 / (2 * mHe * kB)) ^ 3 * (nLiq / zeta32) ^ 2 / Real.pi ^ 3 := by
    unfold Tc3
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    first | ring | (field_simp; ring) | field_simp
  have hpos : 0 < Real.pi ^ 3 := by positivity
  rw [e]
  unfold nLiq zeta32 mHe h kB
  constructor
  · rw [lt_div_iff₀ hpos]; norm_num; nlinarith [hp3, hp3']
  · rw [div_lt_iff₀ hpos]; norm_num; nlinarith [hp3, hp3']

/-- Any positive `T` with `T³ = T_c³` lies between 3.1 K and 3.2 K. -/
theorem Tc_bounds (T : ℝ) (hT : 0 < T) (h3 : T ^ 3 = Tc3) : 3.1 < T ∧ T < 3.2 := by
  obtain ⟨b1, b2⟩ := Tc3_bounds
  constructor
  · by_contra hc
    push_neg at hc
    have : T ^ 3 ≤ (3.1 : ℝ) ^ 3 := pow_le_pow_left₀ hT.le hc 3
    linarith
  · by_contra hc
    push_neg at hc
    have : (3.2 : ℝ) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hc 3
    linarith

/-! ## Experiment: the lambda point -/

/-- Lambda point of helium-4 (K). -/
axiom T_lambda : ℝ
/-- Bar `± 0.0008 K` is ours (value 2.1768 K quoted from memory). -/
axiom T_lambda_bar : 2.1760 ≤ T_lambda ∧ T_lambda ≤ 2.1776

/-- The ideal-gas estimate lies far outside the bar: it exceeds `T_λ` by more than 0.9 K. -/
theorem ideal_Tc_excluded (T : ℝ) (hT : 0 < T) (h3 : T ^ 3 = Tc3) : T_lambda + 0.9 < T := by
  obtain ⟨t1, _⟩ := Tc_bounds T hT h3
  obtain ⟨_, b2⟩ := T_lambda_bar
  linarith

/-- But it is the right scale: `0.68 < T_λ / T_c < 0.71`. -/
theorem ratio_bounds (T : ℝ) (hT : 0 < T) (h3 : T ^ 3 = Tc3) :
    0.68 < T_lambda / T ∧ T_lambda / T < 0.71 := by
  obtain ⟨t1, t2⟩ := Tc_bounds T hT h3
  obtain ⟨b1, b2⟩ := T_lambda_bar
  constructor
  · rw [lt_div_iff₀ hT]; nlinarith
  · rw [div_lt_iff₀ hT]; nlinarith

end

end WikiPhysics.BoseEinsteinStatistics
