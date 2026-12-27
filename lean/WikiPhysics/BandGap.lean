import WikiPhysics.Basic

/-!
# Band gap — פער אסור

* `two_wave`: E± = (a+b)/2 ± s with s² = ((a−b)/2)² + U² solve (a − E)(b − E) = U²; `edge_gap`: at the zone edge the gap is 2U.
* `edge_example`: ε = 0.0381·(2π)² ≈ 1.504 eV.
* `law_of_mass_action`: n·p = Nc·Nv·exp(−Eg/kT), the Fermi level cancels; `intrinsic`: n_i² follows from n = p.
* `hc_over_e`: hc/e = 1239.84 eV·nm from the exact SI constants; `cutoff_*`: threshold wavelengths.
* `alloy`: Al(0.3)Ga(0.7)As; `brus`: the CdSe dot of the article.

**Experimental axiom**: the gap of silicon at 300 K, 1.124 ± 0.005 eV; the central value is the usual handbook value and the bar
is OURS (it covers the spread between sources). `varshni_si_within_error_bar`: Varshni's formula with the published
parameters 1.170 eV, 4.73e-4 eV/K, 636 K falls in the bar. Varshni's formula is an empirical fit, so this is a consistency
check and not a derivation from first principles.

**Not checked:** the effective density of states, the numerical value of n_i, absorption exponents, the Shockley–Queisser limit.
-/

namespace WikiPhysics.BandGap

noncomputable section

theorem two_wave (a b U s : ℝ) (hs : s ^ 2 = ((a - b) / 2) ^ 2 + U ^ 2) :
    (a - ((a + b) / 2 + s)) * (b - ((a + b) / 2 + s)) = U ^ 2 ∧
    (a - ((a + b) / 2 - s)) * (b - ((a + b) / 2 - s)) = U ^ 2 := by
  constructor <;> linear_combination hs

theorem edge_gap (a U : ℝ) (hU : 0 ≤ U) :
    ((a + a) / 2 + Real.sqrt (((a - a) / 2) ^ 2 + U ^ 2)) - ((a + a) / 2 - Real.sqrt (((a - a) / 2) ^ 2 + U ^ 2)) = 2 * U := by
  have : ((a - a) / 2) ^ 2 + U ^ 2 = U ^ 2 := by ring
  rw [this, Real.sqrt_sq hU]; ring

theorem edge_example : |0.0381 * (2 * Real.pi) ^ 2 - 1.504| < 0.001 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  rw [abs_lt]; constructor <;> nlinarith

theorem half_way : |(0.376 + 3.384) / 2 - Real.sqrt (1.504 ^ 2 + 0.25 ^ 2) - 0.355| < 0.001 := by
  have a : (1.5244 : ℝ) < Real.sqrt (1.504 ^ 2 + 0.25 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : Real.sqrt (1.504 ^ 2 + 0.25 ^ 2) < 1.5250 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [abs_lt]; constructor <;> linarith

theorem law_of_mass_action (Nc Nv Ec Ev EF kT : ℝ) :
    (Nc * Real.exp (-(Ec - EF) / kT)) * (Nv * Real.exp (-(EF - Ev) / kT)) = Nc * Nv * Real.exp (-(Ec - Ev) / kT) := by
  rw [show -(Ec - Ev) / kT = -(Ec - EF) / kT + -(EF - Ev) / kT by ring, Real.exp_add]; ring

theorem intrinsic (Nc Nv Eg kT n : ℝ) (hN : 0 ≤ Nc * Nv) (hn : 0 ≤ n) (h : n * n = Nc * Nv * Real.exp (-Eg / kT)) :
    n = Real.sqrt (Nc * Nv) * Real.exp (-Eg / (2 * kT)) := by
  have e2 : Real.exp (-Eg / kT) = Real.exp (-Eg / (2 * kT)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast
    rw [show (2 : ℝ) * (-Eg / (2 * kT)) = (2 * -Eg) / (2 * kT) by ring, mul_div_mul_left _ _ two_ne_zero]
  have h1 : n ^ 2 = (Real.sqrt (Nc * Nv) * Real.exp (-Eg / (2 * kT))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hN, ← e2]; linarith [h, sq n]
  exact (pow_left_inj₀ hn (by positivity) two_ne_zero).mp h1

theorem hc_over_e : |h * c / e * 1e9 - 1239.84| < 0.003 := by
  unfold h c e; rw [abs_lt]; constructor <;> norm_num

theorem cutoff_wavelengths :
    |1239.84 / 1.12 - (1107 : ℝ)| < 0.1 ∧ |1239.84 / 1.42 - (873 : ℝ)| < 0.2 ∧ |1239.84 / 2.42 - (512 : ℝ)| < 0.4 ∧
    |1239.84 / 3.4 - (365 : ℝ)| < 0.4 ∧ |1239.84 / 5.5 - (225 : ℝ)| < 0.5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem alloy : (1.424 : ℝ) + 1.247 * 0.3 = 1.7981 ∧ |1239.84 / 1.7981 - (690 : ℝ)| < 0.6 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem brus : |1.74 + 0.0381 * 9.870 / (0.1009 * 6.25) - 1.786 * 1.44 / (10 * 2.5) - (2.233 : ℝ)| < 0.002 := by
  rw [abs_lt]; constructor <;> norm_num

/-- Varshni's formula -/
def varshni (E0 α β T : ℝ) : ℝ := E0 - α * T ^ 2 / (T + β)

theorem varshni_gaas : |varshni 1.519 5.405e-4 204 300 - 1.4225| < 0.0005 := by
  unfold varshni; rw [abs_lt]; constructor <;> norm_num

theorem varshni_ge : |varshni 0.7437 4.774e-4 235 300 - 0.6634| < 0.0005 := by
  unfold varshni; rw [abs_lt]; constructor <;> norm_num

/-- measured gap of silicon at 300 K, eV -/
axiom Eg_Si : ℝ
/-- 1.124 ± 0.005 eV (handbook value; the bar is ours) -/
axiom Eg_Si_bar : (pm 1.124 0.005).mem Eg_Si

theorem varshni_si_within_error_bar : (pm 1.124 0.005).mem (varshni 1.170 4.73e-4 636 300) := by
  unfold varshni; constructor <;> norm_num [pm]

theorem si_threshold : 1090 < 1239.84 / Eg_Si ∧ 1239.84 / Eg_Si < 1120 := by
  obtain ⟨a, b⟩ := Eg_Si_bar
  simp only [pm] at a b
  have hp : 0 < Eg_Si := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

end

end WikiPhysics.BandGap
