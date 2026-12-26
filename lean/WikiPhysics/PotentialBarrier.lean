import Mathlib
import WikiPhysics.Basic

/-!
# Rectangular potential barrier (מחסום פוטנציאל)

**No experimental axiom.** The article's numbers are model calculations (an electron at
1 eV on a 2 eV, 0.5 nm barrier); we know of no single measured transmission of a
rectangular barrier with a published error bar that the model could be tested against.
What is proved:

* `inv_t_sq`: `cosh² x + ((κ²−k²)/(2kκ))² sinh² x = 1 + ((κ²+k²)/(2kκ))² sinh² x` —
  the step from `1/t = e^{ikL}[cosh κL + i (κ²−k²)/(2kκ) sinh κL]` to the transmission
  formula `T = [1 + V₀² sinh²(κL)/(4E(V₀−E))]⁻¹` (with `κ²+k² = 2mV₀/ħ²`);
* `resonance`: above the barrier, `T = 1` whenever `k₂L = nπ`;
* `Tsub_half`: for `E = V₀/2` the formula reduces to `T = 1/cosh²(κL)`;
* `kL_bounds`: for the electron example, `κL = √(8π² m_e e L²/h²)` (E = 1 eV, `V₀ − E = 1 eV`,
  `L = 0.5 nm`; exact SI `h`, `e`, CODATA bar of `m_e` from `Basic`) lies between 2.56 and 2.57;
* `T_example`: hence `0.022 < T < 0.025` (the article's value is 0.0235). The exponential is
  bounded by `1.1725¹⁶ ≤ (1.01¹⁶)¹⁶ ≤ e^{2.56}` and
  `e^{2.57} ≤ ((1 − 2.57/256)⁻¹⁶)¹⁶ ≤ 1.1753¹⁶`, both from `1 + x ≤ eˣ`.
* Not formalised: the WKB formula, the STM and alpha-decay estimates (stated in the article
  as approximate numbers).
-/

namespace WikiPhysics.PotentialBarrier

open WikiPhysics Real

noncomputable section

/-- Transmission below the barrier top, `eps = E/V₀`, `x = κL`. -/
def Tsub (eps x : ℝ) : ℝ := 1 / (1 + Real.sinh x ^ 2 / (4 * eps * (1 - eps)))

/-- Transmission above the barrier top, `eps = E/V₀`, `y = k₂L`. -/
def Tover (eps y : ℝ) : ℝ := 1 / (1 + Real.sin y ^ 2 / (4 * eps * (eps - 1)))

theorem inv_t_sq (k kap x : ℝ) (hk : k ≠ 0) (hkap : kap ≠ 0) :
    Real.cosh x ^ 2 + ((kap ^ 2 - k ^ 2) / (2 * k * kap)) ^ 2 * Real.sinh x ^ 2
      = 1 + ((kap ^ 2 + k ^ 2) / (2 * k * kap)) ^ 2 * Real.sinh x ^ 2 := by
  rw [Real.cosh_sq]
  first | (field_simp; ring) | field_simp

theorem resonance (eps : ℝ) (n : ℕ) : Tover eps (n * π) = 1 := by
  simp [Tover, Real.sin_nat_mul_pi]

theorem Tsub_half (x : ℝ) : Tsub (1 / 2) x = 1 / Real.cosh x ^ 2 := by
  unfold Tsub
  have h4 : (4 : ℝ) * (1 / 2) * (1 - 1 / 2) = 1 := by norm_num
  rw [h4, div_one, Real.cosh_sq]
  first | ring | rw [add_comm]

/-- Barrier width, m. -/
def L : ℝ := 0.5e-9

/-- `κL` for `V₀ − E = 1 eV`: `κ² = 2 m_e (1 eV)/ħ² = 8π² m_e e/h²`. -/
def kL : ℝ := Real.sqrt (8 * π ^ 2 * m_e * e * L ^ 2 / h ^ 2)

lemma X_bounds : (2.56 : ℝ) ^ 2 < 8 * π ^ 2 * m_e * e * L ^ 2 / h ^ 2 ∧
    8 * π ^ 2 * m_e * e * L ^ 2 / h ^ 2 < (2.57 : ℝ) ^ 2 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  obtain ⟨hm1, hm2⟩ := m_e_bar
  have hm0 : 0 < m_e := m_e_pos
  have hpi2lo : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hpi2hi : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hlo : (3.1415 : ℝ) ^ 2 * 9.1093837111e-31 < π ^ 2 * m_e := by
    nlinarith [mul_pos (sub_pos.mpr hpi2lo) hm0]
  have hhi : π ^ 2 * m_e < (3.1416 : ℝ) ^ 2 * 9.1093837167e-31 := by
    nlinarith [mul_pos (sub_pos.mpr hpi2hi) hm0]
  unfold h e L
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith

theorem kL_bounds : (2.56 : ℝ) < kL ∧ kL < 2.57 := by
  obtain ⟨h1, h2⟩ := X_bounds
  unfold kL
  constructor
  · have hs := Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq (by norm_num)] at hs
  · have hs := Real.sqrt_lt_sqrt (le_of_lt (lt_trans (by norm_num : (0:ℝ) < 2.56 ^ 2) h1)) h2
    rwa [Real.sqrt_sq (by norm_num)] at hs

lemma exp_lo : (1.1725 : ℝ) ^ 16 ≤ Real.exp 2.56 := by
  have a1 : (1.01 : ℝ) ≤ Real.exp 0.01 := by
    have := Real.add_one_le_exp (0.01 : ℝ); linarith
  have a2 : Real.exp 0.16 = Real.exp 0.01 ^ 16 := by
    rw [← Real.exp_nat_mul]; norm_num
  have a3 : (1.1725 : ℝ) ≤ Real.exp 0.16 := by
    rw [a2]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a1 16)
  have a4 : Real.exp 2.56 = Real.exp 0.16 ^ 16 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [a4]
  exact pow_le_pow_left₀ (by norm_num) a3 16

lemma exp_hi : Real.exp 2.57 ≤ (1.1753 : ℝ) ^ 16 := by
  have hneg := Real.add_one_le_exp (-(2.57 / 256) : ℝ)
  have hprod : Real.exp (2.57 / 256) * Real.exp (-(2.57 / 256)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos := Real.exp_pos (2.57 / 256 : ℝ)
  have b1 : Real.exp (2.57 / 256) ≤ 25600 / 25343 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have b2 : Real.exp (2.57 / 16) = Real.exp (2.57 / 256) ^ 16 := by
    rw [← Real.exp_nat_mul]; norm_num
  have b3 : Real.exp (2.57 / 16) ≤ 1.1753 := by
    rw [b2]; exact le_trans (pow_le_pow_left₀ hpos.le b1 16) (by norm_num)
  have b4 : Real.exp 2.57 = Real.exp (2.57 / 16) ^ 16 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [b4]
  exact pow_le_pow_left₀ (Real.exp_pos _).le b3 16

theorem T_example : (0.022 : ℝ) < Tsub (1 / 2) kL ∧ Tsub (1 / 2) kL < 0.025 := by
  rw [Tsub_half]
  obtain ⟨hk1, hk2⟩ := kL_bounds
  have hX1 : (12.7 : ℝ) < Real.exp kL :=
    lt_of_lt_of_le (by norm_num) (le_trans exp_lo (Real.exp_le_exp.mpr hk1.le))
  have hX2 : Real.exp kL < 13.4 :=
    lt_of_le_of_lt (le_trans (Real.exp_le_exp.mpr hk2.le) exp_hi) (by norm_num)
  have hc : Real.cosh kL = (Real.exp kL + Real.exp (-kL)) / 2 := Real.cosh_eq kL
  have hn : Real.exp (-kL) * Real.exp kL = 1 := by
    rw [← Real.exp_add]; simp
  have hnpos : 0 < Real.exp (-kL) := Real.exp_pos _
  have hnup : Real.exp (-kL) < 0.079 := by nlinarith
  have hC1 : (6.35 : ℝ) < Real.cosh kL := by rw [hc]; linarith
  have hC2 : Real.cosh kL < 6.74 := by rw [hc]; linarith
  have hCpos : 0 < Real.cosh kL ^ 2 := by positivity
  have hsq1 : Real.cosh kL ^ 2 < (6.74 : ℝ) ^ 2 := by nlinarith
  have hsq2 : (6.35 : ℝ) ^ 2 < Real.cosh kL ^ 2 := by nlinarith
  constructor
  · rw [lt_div_iff₀ hCpos]; nlinarith
  · rw [div_lt_iff₀ hCpos]; nlinarith

end

end WikiPhysics.PotentialBarrier
