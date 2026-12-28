import WikiPhysics.Basic

/-!
# Cosmological constant — קבוע קוסמולוגי

**Experimental axioms** (published standard uncertainties):
* Planck 2018 (TT,TE,EE+lowE+lensing): H₀ = 67.36(54) km/s/Mpc, Ω_Λ = 0.6847(73);
* age of the globular cluster M92: 13.80 ± 0.75 billion years (Ying et al. 2023).

* `lambda_value`: Λ = 3H₀²Ω_Λ/c² lies between 1.05e-52 and 1.13e-52 m⁻² for all values inside the bars.
* `age_with_lambda_within_error_bar`: for the central Planck values the flat ΛCDM age (2/3)/(H₀√Ω_Λ)·ln((1+√Ω_Λ)/√Ω_m) lies inside the bar of M92.
* `matter_only_outside_error_bar`: (2/3)/H₀ is far below it.

Theory: `piston` (p = −ε), `source` (ρ + 3p = −2ρ), `einstein_static`, `instability` (linearised), `acceleration_start`, `scaling_step`.
**Not checked:** the field equations, the age integral, the supernova distances, the DESI statement.
-/

namespace WikiPhysics.CosmologicalConstantMain

noncomputable section

axiom H0 : ℝ
/-- km/s/Mpc -/
axiom H0_bar : (pm 67.36 0.54).mem H0
axiom OL : ℝ
axiom OL_bar : (pm 0.6847 0.0073).mem OL
axiom age_M92 : ℝ
/-- billion years -/
axiom age_M92_bar : (pm 13.80 0.75).mem age_M92

/-- Λ in m⁻², H in km/s/Mpc -/
def Lam (H O : ℝ) : ℝ := 3 * (H * 1000 / 3.0856775815e22) ^ 2 * O / c ^ 2

theorem lambda_value : (1.05e-52 : ℝ) < Lam H0 OL ∧ Lam H0 OL < (1.13e-52 : ℝ) := by
  obtain ⟨a, b⟩ := H0_bar
  obtain ⟨d, f⟩ := OL_bar
  have a' : (66.82 : ℝ) ≤ H0 := le_trans (by norm_num) a
  have b' : H0 ≤ (67.9 : ℝ) := le_trans b (by norm_num)
  have d' : (0.6774 : ℝ) ≤ OL := le_trans (by norm_num) d
  have f' : OL ≤ (0.692 : ℝ) := le_trans f (by norm_num)
  have h1 : (66.82 : ℝ) ^ 2 ≤ H0 ^ 2 := pow_le_pow_left₀ (by norm_num) a' 2
  have h2 : H0 ^ 2 ≤ (67.9 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) b' 2
  have l : (66.82 : ℝ) ^ 2 * 0.6774 ≤ H0 ^ 2 * OL := mul_le_mul h1 d' (by norm_num) (sq_nonneg _)
  have u : H0 ^ 2 * OL ≤ (67.9 : ℝ) ^ 2 * 0.692 := mul_le_mul h2 f' (by linarith) (by norm_num)
  have key : Lam H0 OL = H0 ^ 2 * OL * (3 * (1000 / 3.0856775815e22) ^ 2 / c ^ 2) := by unfold Lam; ring
  rw [key]
  unfold c
  constructor
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right l (by norm_num))
    norm_num
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right u (by norm_num)) ?_
    norm_num

/-- Hubble time in billion years for H in km/s/Mpc -/
def hubbleTime (H : ℝ) : ℝ := 977.792 / H

/-- logarithm of 3.2546, bounded through powers of two -/
theorem log_bounds (x : ℝ) (h1 : (3.254 : ℝ) < x) (h2 : x < (3.255 : ℝ)) : 1.178 < Real.log x ∧ Real.log x < 1.1804 := by
  have hx : 0 < x := by linarith
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor
  · have : Real.log ((2 : ℝ) ^ 17) < Real.log (x ^ 10) :=
      Real.log_lt_log (by norm_num) (lt_trans (by norm_num) (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)))
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith
  · have : Real.log (x ^ 37) < Real.log ((2 : ℝ) ^ 63) :=
      Real.log_lt_log (by positivity) (lt_trans (pow_lt_pow_left₀ h2 hx.le (by norm_num)) (by norm_num))
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith

def ageLCDM (H O : ℝ) : ℝ := 2 / 3 * hubbleTime H / Real.sqrt O * Real.log ((1 + Real.sqrt O) / Real.sqrt (1 - O))

theorem age_with_lambda_within_error_bar : (pm 13.80 0.75).mem (ageLCDM 67.36 0.6847) := by
  have s1 : (0.82746 : ℝ) < Real.sqrt 0.6847 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s2 : Real.sqrt 0.6847 < (0.82747 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e : (1 : ℝ) - 0.6847 = 0.3153 := by norm_num
  have m1 : (0.56151 : ℝ) < Real.sqrt 0.3153 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have m2 : Real.sqrt 0.3153 < (0.56153 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hm : 0 < Real.sqrt 0.3153 := by linarith
  have hs : 0 < Real.sqrt 0.6847 := by linarith
  have x1 : (3.254 : ℝ) < (1 + Real.sqrt 0.6847) / Real.sqrt 0.3153 := by rw [lt_div_iff₀ hm]; linarith
  have x2 : (1 + Real.sqrt 0.6847) / Real.sqrt 0.3153 < (3.255 : ℝ) := by rw [div_lt_iff₀ hm]; linarith
  obtain ⟨l1, l2⟩ := log_bounds _ x1 x2
  unfold ageLCDM hubbleTime
  rw [e, div_mul_eq_mul_div]
  constructor
  · show (13.80 : ℝ) - 0.75 ≤ _
    rw [le_div_iff₀ hs]; norm_num at l1 l2 s2 ⊢; linarith
  · show _ ≤ (13.80 : ℝ) + 0.75
    rw [div_le_iff₀ hs]; norm_num at l1 l2 s1 ⊢; linarith

theorem matter_only_outside_error_bar : 2 / 3 * hubbleTime H0 < age_M92 - 3 := by
  have a : (67.36 : ℝ) - 0.54 ≤ H0 := H0_bar.1
  have b : (13.80 : ℝ) - 0.75 ≤ age_M92 := age_M92_bar.1
  have hp : 0 < H0 := by linarith
  have h : hubbleTime H0 < 14.64 := by unfold hubbleTime; rw [div_lt_iff₀ hp]; linarith
  linarith

/-- adding volume dV of vacuum: ε dV = −p dV -/
theorem piston (eps p dV : ℝ) (h : dV ≠ 0) (first_law : eps * dV = -(p * dV)) : p = -eps := by
  have : (p + eps) * dV = 0 := by linear_combination first_law
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · exact absurd h' h

theorem source (rho : ℝ) : rho + 3 * (-rho) = -2 * rho := by ring

/-- static solution: g = 4πG/3 ρ, L = Λc²/3, k = Kc²/a² -/
theorem einstein_static (g L k : ℝ) (h1 : 0 = 2 * g + L - k) (h2 : 0 = -g + L) : L = g ∧ k = 3 * L := by
  constructor <;> linarith

theorem instability (g d : ℝ) (h : 1 + d ≠ 0) : (-g / (1 + d) ^ 3 + g) * (1 + d) ^ 2 = g * d * (3 + 3 * d + d ^ 2) / (1 + d) := by
  have : (-g / (1 + d) ^ 3 + g) = g * ((1 + d) ^ 3 - 1) / (1 + d) ^ 3 := by
    field_simp; ring
  rw [this]
  field_simp
  ring

theorem acceleration_start : |(0.3153 / (2 * 0.6847) : ℝ) - 0.613 ^ 3| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

/-- the critical a: derivative of U(a) = −A/a − B a²/2 vanishes when A = B a³ -/
theorem hilltop (A B a : ℝ) (ha : a ≠ 0) (h : A = B * a ^ 3) : A / a ^ 2 - B * a = 0 := by
  rw [h, sub_eq_zero, div_eq_iff (pow_ne_zero 2 ha)]; ring

theorem horizon : (1.65e26 : ℝ) ^ 2 < 3 / 1.09e-52 ∧ 3 / 1.09e-52 < (1.67e26 : ℝ) ^ 2 := by constructor <;> norm_num

theorem supernova : |(0.4387 / 0.3670 : ℝ) ^ 2 - 1.43| < 0.002 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.CosmologicalConstantMain
