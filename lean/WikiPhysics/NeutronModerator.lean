import WikiPhysics.Basic

/-!
# Neutron moderator — מאט נייטרונים

Checks of the derivations and worked numbers in the article.

Kinematics (exact algebra):
* `ratio_alpha_form`: `(A² + 2Aμ + 1)/(A + 1)² = ((1 + α) + (1 − α)μ)/2` with `α = ((A − 1)/(A + 1))²`;
* `ratio_head_on`: a head-on collision (μ = −1) leaves the fraction `α`;
* `mean_ratio`: the average of a linear function `p + qμ` over μ uniform on [−1, 1] is `p`
  (so the mean of E'/E is (1 + α)/2);
* `alpha_H`, `alpha_C`, `loss_C`: α = 0 for A = 1, α = 121/169 for A = 12, mean loss (1 − α)/2 = 24/169.

Mean logarithmic decrement:
* `xi_integral`: `∫_α^1 (−ln x) dx = 1 − α + α ln α` for 0 < α ≤ 1 (antiderivative x − x ln x);
* `xi_from_alpha`: `1 + α ln α/(1 − α) = 1 + (A − 1)²/(2A) · ln((A − 1)/(A + 1))` for A > 1;
* `xi_D`: ξ(2) ∈ (0.7253, 0.7254); `xi_C`: ξ(12) ∈ (0.1577, 0.1579); `xi_O`: ξ(16) ∈ (0.1199, 0.1200)
  (logarithms bounded with Mathlib's error bound for the series of ln(1 − x));
* `log_8e7`: ln(8·10⁷) ∈ (18.19, 18.21); `collisions_D`, `collisions_C`: 25 < n_D < 25.2 and 115 < n_C < 116.

Mixtures and moderating ratios (plain arithmetic with the cross sections quoted in the article, which are
approximate values quoted from memory): `xi_H2O`, `xi_D2O`, `ratio_H2O`, `ratio_D2O`, `ratio_D2O_impure`,
`ratio_graphite`.

Speeds: `thermal_speed` (v_p² = 2k_BT/m_n at 293.6 K lies between 2199² and 2201² m²/s², and k_BT ≈ 0.0253 eV)
and `fast_speed` (a 2 MeV neutron moves at 6.5–6.6 % of c). The neutron mass is quoted from memory (CODATA).

**No experimental axiom.** The article's numbers are kinematic consequences of elastic two-body scattering,
evaluated with tabulated cross sections that are inputs, not predictions; there is no independent measured
value in the article for the theory to be compared with.
-/

namespace WikiPhysics.NeutronModerator

open Real

noncomputable section

/-- α = ((A − 1)/(A + 1))²: the smallest fraction of energy a neutron can keep. -/
def alpha (A : ℝ) : ℝ := ((A - 1) / (A + 1)) ^ 2

/-- E'/E after an elastic collision with a nucleus of mass A at rest, μ = cos θ_CM. -/
def ratio (A μ : ℝ) : ℝ := (A ^ 2 + 2 * A * μ + 1) / (A + 1) ^ 2

/-- Mean logarithmic energy decrement. -/
def xi (A : ℝ) : ℝ := 1 + (A - 1) ^ 2 / (2 * A) * Real.log ((A - 1) / (A + 1))

theorem ratio_alpha_form (A μ : ℝ) (hA : 0 < A) :
    ratio A μ = ((1 + alpha A) + (1 - alpha A) * μ) / 2 := by
  unfold ratio alpha
  have h : A + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem ratio_head_on (A : ℝ) : ratio A (-1) = alpha A := by
  unfold ratio alpha
  rw [div_pow]
  ring

theorem mean_ratio (p q : ℝ) : (∫ μ in (-1 : ℝ)..1, (p + q * μ)) / 2 = p := by
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  first | (simp; ring) | simp | norm_num

theorem alpha_H : alpha 1 = 0 := by unfold alpha; norm_num
theorem alpha_C : alpha 12 = 121 / 169 := by unfold alpha; norm_num
theorem loss_C : (1 - alpha 12) / 2 = 24 / 169 := by rw [alpha_C]; norm_num

/-! ## The integral behind ξ -/

theorem xi_integral (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ x in a..1, -Real.log x = 1 - a + a * Real.log a := by
  have hsub : Set.uIcc a 1 ⊆ {0}ᶜ := by
    intro x hx
    rw [Set.uIcc_of_le ha1] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hd : ∀ x ∈ Set.uIcc a 1,
      HasDerivAt (fun t => t - t * Real.log t) (-Real.log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hsub hx
    have h2 : HasDerivAt (fun t => t - t * Real.log t) (1 - (1 * Real.log x + x * x⁻¹)) x :=
      (hasDerivAt_id' x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0))
    convert h2 using 1
    rw [mul_inv_cancel₀ hx0]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable ((Real.continuousOn_log.mono hsub).neg))]
  rw [Real.log_one]
  ring

theorem xi_from_alpha (A : ℝ) (hA : 1 < A) :
    1 + alpha A * Real.log (alpha A) / (1 - alpha A) = xi A := by
  unfold alpha xi
  rw [Real.log_pow]
  push_cast
  have h1 : A + 1 ≠ 0 := by linarith
  have hA0 : A ≠ 0 := by linarith
  have h2 : (1 : ℝ) - ((A - 1) / (A + 1)) ^ 2 = 4 * A / (A + 1) ^ 2 := by
    field_simp
    ring
  rw [h2]
  field_simp
  ring

/-! ## Logarithms from the series of ln(1 − x) -/

theorem log_series (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) :
    |(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + Real.log (1 - x)| ≤ x ^ (n + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_pos hx0]; exact hx1) n
  rwa [abs_of_pos hx0] at h

theorem log_11_13 : -0.16706 < Real.log (11 / 13) ∧ Real.log (11 / 13) < -0.16704 := by
  have h := log_series (2 / 13) (by norm_num) (by norm_num) 6
  rw [show (1 : ℝ) - 2 / 13 = 11 / 13 by norm_num] at h
  generalize Real.log (11 / 13) = L at h ⊢
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

theorem log_15_17 : -0.125164 < Real.log (15 / 17) ∧ Real.log (15 / 17) < -0.125162 := by
  have h := log_series (2 / 17) (by norm_num) (by norm_num) 6
  rw [show (1 : ℝ) - 2 / 17 = 15 / 17 by norm_num] at h
  generalize Real.log (15 / 17) = L at h ⊢
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

theorem log_3_4 : -0.287690 < Real.log (3 / 4) ∧ Real.log (3 / 4) < -0.287675 := by
  have h := log_series (1 / 4) (by norm_num) (by norm_num) 8
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
  generalize Real.log (3 / 4) = L at h ⊢
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

theorem log_4_5 : -0.223145 < Real.log (4 / 5) ∧ Real.log (4 / 5) < -0.223142 := by
  have h := log_series (1 / 5) (by norm_num) (by norm_num) 8
  rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at h
  generalize Real.log (4 / 5) = L at h ⊢
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

theorem log_three_eq : Real.log 3 = Real.log (3 / 4) + 2 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

theorem log_ten_eq : Real.log 10 = 3 * Real.log 2 - Real.log (4 / 5) := by
  rw [Real.log_div (by norm_num) (by norm_num), show (10 : ℝ) = 2 * 5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-! ## ξ for D, C, O -/

theorem xi_D : 0.7253 < xi 2 ∧ xi 2 < 0.7254 := by
  have e : xi 2 = 1 - Real.log 3 / 4 := by
    unfold xi
    rw [show ((2 : ℝ) - 1) / (2 + 1) = 3⁻¹ by norm_num, Real.log_inv]
    ring
  rw [e, log_three_eq]
  obtain ⟨a, b⟩ := log_3_4
  have l1 := Real.log_two_gt_d9; have l2 := Real.log_two_lt_d9
  constructor <;> linarith

theorem xi_C : 0.1577 < xi 12 ∧ xi 12 < 0.1579 := by
  have e : xi 12 = 1 + 121 / 24 * Real.log (11 / 13) := by
    unfold xi
    rw [show ((12 : ℝ) - 1) / (12 + 1) = 11 / 13 by norm_num]
    norm_num
  rw [e]
  obtain ⟨a, b⟩ := log_11_13
  constructor <;> linarith

theorem xi_O : 0.1199 < xi 16 ∧ xi 16 < 0.1200 := by
  have e : xi 16 = 1 + 225 / 32 * Real.log (15 / 17) := by
    unfold xi
    rw [show ((16 : ℝ) - 1) / (16 + 1) = 15 / 17 by norm_num]
    norm_num
  rw [e]
  obtain ⟨a, b⟩ := log_15_17
  constructor <;> linarith

/-! ## Number of collisions from 2 MeV to 0.025 eV -/

theorem log_8e7_eq : Real.log 80000000 = 3 * Real.log 2 + 7 * Real.log 10 := by
  rw [show (80000000 : ℝ) = 2 ^ 3 * 10 ^ 7 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem log_8e7 : 18.19 < Real.log 80000000 ∧ Real.log 80000000 < 18.21 := by
  rw [log_8e7_eq, log_ten_eq]
  obtain ⟨a, b⟩ := log_4_5
  have l1 := Real.log_two_gt_d9; have l2 := Real.log_two_lt_d9
  constructor <;> linarith

theorem ratio_8e7 : (2e6 : ℝ) / 0.025 = 80000000 := by norm_num

/-- n_D = ln(8·10⁷)/ξ_D lies in (25, 25.2). -/
theorem collisions_D : 25 * xi 2 < Real.log 80000000 ∧ Real.log 80000000 < 25.2 * xi 2 := by
  obtain ⟨a, b⟩ := xi_D
  obtain ⟨c, d⟩ := log_8e7
  constructor <;> linarith

/-- n_C = ln(8·10⁷)/ξ_C lies in (115, 116). -/
theorem collisions_C : 115 * xi 12 < Real.log 80000000 ∧ Real.log 80000000 < 116 * xi 12 := by
  obtain ⟨a, b⟩ := xi_C
  obtain ⟨c, d⟩ := log_8e7
  constructor <;> linarith

/-! ## Mixtures (cross sections in barns, approximate) -/

/-- ξ(H₂O) = (2·20·1 + 3.8 ξ_O)/43.8 lies in (0.9236, 0.9237) (stated multiplied out by 43.8). -/
theorem xi_H2O : 0.9236 * 43.8 < 2 * 20 * 1 + 3.8 * xi 16 ∧ 2 * 20 * 1 + 3.8 * xi 16 < 0.9237 * 43.8 := by
  obtain ⟨a, b⟩ := xi_O
  constructor <;> norm_num <;> linarith

/-- ξ(D₂O) = (2·3.4 ξ_D + 3.8 ξ_O)/10.6 lies in (0.508, 0.509) (stated multiplied out by 10.6). -/
theorem xi_D2O : 0.508 * 10.6 < 2 * 3.4 * xi 2 + 3.8 * xi 16 ∧ 2 * 3.4 * xi 2 + 3.8 * xi 16 < 0.509 * 10.6 := by
  obtain ⟨a, b⟩ := xi_D
  obtain ⟨c, d⟩ := xi_O
  constructor <;> norm_num <;> linarith

/-- Moderating ratio of light water: 43.8 b × 0.9236 / 0.664 b ≈ 61 (the density cancels). -/
theorem ratio_H2O : 60 < (43.8 : ℝ) * 0.9236 / 0.664 ∧ (43.8 : ℝ) * 0.9236 / 0.664 < 62 := by
  constructor <;> norm_num

/-- Heavy water: 10.6 b × 0.5083 / 0.00123 b ≈ 4380. -/
theorem ratio_D2O : 4370 < (10.6 : ℝ) * 0.5083 / 0.00123 ∧ (10.6 : ℝ) * 0.5083 / 0.00123 < 4390 := by
  constructor <;> norm_num

/-- Heavy water with 0.25 % light water: Σa = 4.09e-5 + 0.0025 × 0.0221 cm⁻¹, ratio ≈ 1860. -/
theorem ratio_D2O_impure :
    (0.0025 : ℝ) * 0.0221 = 5.525e-5 ∧
    1855 < (0.179 : ℝ) / (4.09e-5 + 0.0025 * 0.0221) ∧ (0.179 : ℝ) / (4.09e-5 + 0.0025 * 0.0221) < 1865 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num

/-- Graphite: 4.7 b × 0.158 / 0.0035 b ≈ 212. -/
theorem ratio_graphite : 211 < (4.7 : ℝ) * 0.158 / 0.0035 ∧ (4.7 : ℝ) * 0.158 / 0.0035 < 213 := by
  constructor <;> norm_num

/-- Number densities (per cm³): water 3.33e22, heavy water 3.32e22, graphite 8.02e22. -/
theorem densities :
    3.33e22 < (0.997 : ℝ) / 18.02 * 6.02214076e23 ∧ (0.997 : ℝ) / 18.02 * 6.02214076e23 < 3.34e22 ∧
    3.32e22 < (1.105 : ℝ) / 20.03 * 6.02214076e23 ∧ (1.105 : ℝ) / 20.03 * 6.02214076e23 < 3.33e22 ∧
    8.02e22 < (1.6 : ℝ) / 12.011 * 6.02214076e23 ∧ (1.6 : ℝ) / 12.011 * 6.02214076e23 < 8.03e22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## Speeds -/

/-- Neutron mass, kg (CODATA value, quoted from memory). -/
def mn : ℝ := 1.67492750e-27

/-- At 293.6 K: k_BT ∈ (0.02530, 0.02531) eV and v_p² = 2k_BT/m_n ∈ (2199², 2201²) m²/s². -/
theorem thermal_speed :
    0.02530 * e < kB * 293.6 ∧ kB * 293.6 < 0.02531 * e ∧
    2199 ^ 2 * mn < 2 * kB * 293.6 ∧ 2 * kB * 293.6 < 2201 ^ 2 * mn := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [kB, e, mn]

/-- A 2 MeV neutron: (0.065 c)² < 2E/m_n < (0.066 c)². -/
theorem fast_speed :
    (0.065 * c) ^ 2 * mn < 2 * (2e6 * e) ∧ 2 * (2e6 * e) < (0.066 * c) ^ 2 * mn := by
  constructor <;> norm_num [c, e, mn]

/-- Energy reduction factor 2 MeV / 0.025 eV and the thermal wavelength check
    λ = h/(m_n v) at 2200 m/s lies in (1.79, 1.81) Å. -/
theorem thermal_wavelength :
    1.79e-10 * (mn * 2200) < h ∧ h < 1.81e-10 * (mn * 2200) := by
  constructor <;> norm_num [h, mn]

end

end WikiPhysics.NeutronModerator
