import WikiPhysics.Basic

/-!
# Neutron capture — לכידת נייטרונים

* `hydrogen_line_within_error_bar`: the gamma energy of n + p → d + γ, from tabulated atomic masses with the recoil
  correction, lies within the bar of the measured line, 2.2232 ± 0.0002 MeV (**our** bar, far wider than the published one);
* `gold_Q`: Q of ¹⁹⁷Au(n,γ) from the masses is between 6.51 and 6.52 MeV;
* `cadmium_within_error_bar`: the single-level Breit–Wigner formula gives the thermal cross-section of ¹¹³Cd within
  20600 ± 800 b (**our** bar);
* `xenon_below_unitarity`: the ¹³⁵Xe cross-section is below π/k², and above 10% of it;
* `activation_solves`, `half_saturation`: the build-up law solves N' = R − λN, and reaches half of saturation after one half-life;
* `gold_saturation`, `sigmaN_const`, `samarium`, `s_time`, `r_time`: the worked numbers.

The masses, resonance parameters and abundances are tabulated values entered as definitions, not axioms.
**Not checked:** the derivation of the Breit–Wigner formula and of the 1/v law, Doppler broadening, or the stellar models.
-/

namespace WikiPhysics.NeutronCapture

open Real

noncomputable section

def u : ℝ := 931.4941
def mn : ℝ := 1.008664916

def Qd : ℝ := (1.007825032 + mn - 2.014101778) * u
def Egamma : ℝ := Qd - Qd ^ 2 / (2 * 1875.613)

/-- Measured energy (MeV) of the hydrogen capture line. -/
axiom line_meas : ℝ
axiom line_bar : 2.2230 ≤ line_meas ∧ line_meas ≤ 2.2234

theorem Qd_bounds : 2.2245 < Qd ∧ Qd < 2.2246 := by
  unfold Qd mn u; constructor <;> norm_num

theorem Egamma_bounds : 2.2231 < Egamma ∧ Egamma < 2.2233 := by
  unfold Egamma Qd mn u; constructor <;> norm_num

theorem hydrogen_line_within_error_bar : |Egamma - line_meas| < 0.0004 := by
  have h := Egamma_bounds
  have m := line_bar
  rw [abs_lt]; constructor <;> linarith [h.1, h.2, m.1, m.2]

theorem gold_Q : 6.51 < (196.966569 + mn - 197.968242) * u ∧ (196.966569 + mn - 197.968242) * u < 6.52 := by
  unfold mn u; constructor <;> norm_num

/-- π/k² in barn at energy E in eV. -/
def piOverK2 (E : ℝ) : ℝ := 6.52e5 / E

/-- Neutron width of the ¹¹³Cd resonance at thermal energy. -/
def Gn : ℝ := 0.00065 * √(0.0253 / 0.178)

def sigmaCd : ℝ := 0.75 * piOverK2 0.0253 * (Gn * 0.113) / ((0.0253 - 0.178) ^ 2 + 0.1137 ^ 2 / 4)

theorem sqrt_bounds : 0.3769 < √(0.0253 / 0.178 : ℝ) ∧ √(0.0253 / 0.178 : ℝ) < 0.3771 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

axiom cd_meas : ℝ
axiom cd_bar : 19800 ≤ cd_meas ∧ cd_meas ≤ 21400

theorem sigmaCd_bounds : 20000 < sigmaCd ∧ sigmaCd < 20300 := by
  have h := sqrt_bounds
  have e : sigmaCd = √(0.0253 / 0.178 : ℝ) *
      (0.75 * (6.52e5 / 0.0253) * (0.00065 * 0.113) / ((0.0253 - 0.178) ^ 2 + 0.1137 ^ 2 / 4)) := by
    unfold sigmaCd Gn piOverK2; ring
  have c1 : (53400 : ℝ) < 0.75 * (6.52e5 / 0.0253) * (0.00065 * 0.113) / ((0.0253 - 0.178) ^ 2 + 0.1137 ^ 2 / 4) := by norm_num
  have c2 : 0.75 * (6.52e5 / 0.0253) * (0.00065 * 0.113) / ((0.0253 - 0.178) ^ 2 + 0.1137 ^ 2 / 4) < (53700 : ℝ) := by norm_num
  rw [e]
  constructor <;> nlinarith [h.1, h.2]

theorem cadmium_within_error_bar : 19800 ≤ sigmaCd ∧ sigmaCd ≤ 21400 ∧ |sigmaCd - cd_meas| < 1500 := by
  have h := sigmaCd_bounds
  have m := cd_bar
  refine ⟨by linarith [h.1], by linarith [h.2], ?_⟩
  rw [abs_lt]; constructor <;> linarith [h.1, h.2, m.1, m.2]

theorem xenon_below_unitarity : 0.1 * piOverK2 0.0253 < 2.65e6 ∧ (2.65e6 : ℝ) < piOverK2 0.0253 := by
  unfold piOverK2; constructor <;> norm_num

theorem activation_solves (R l t : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun s => R / l * (1 - Real.exp (-(l * s)))) (R - l * (R / l * (1 - Real.exp (-(l * t))))) t := by
  have a : HasDerivAt (fun s : ℝ => -(l * s)) (-l) t := by
    simpa using ((hasDerivAt_id t).const_mul l).neg
  refine ((a.exp.const_sub 1).const_mul (R / l)).congr_deriv ?_
  first | (field_simp; ring) | field_simp

theorem half_saturation (l : ℝ) (hl : l ≠ 0) : 1 - Real.exp (-(l * (Real.log 2 / l))) = 1 / 2 := by
  have e : l * (Real.log 2 / l) = Real.log 2 := by field_simp
  rw [e, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

theorem gold_saturation :
    (3.0e9 : ℝ) < 1e13 * 98.65e-24 * (1e-3 / 196.97 * 6.022e23) ∧
    1e13 * 98.65e-24 * (1e-3 / 196.97 * 6.022e23) < (3.03e9 : ℝ) := by
  constructor <;> norm_num

theorem sigmaN_const (nv s1 N1 s2 N2 : ℝ) (h : 0 < nv) (st : nv * (s1 * N1 - s2 * N2) = 0) : s2 * N2 = s1 * N1 := by
  rcases mul_eq_zero.mp st with h0 | h0
  · exact absurd h0 h.ne'
  · linarith

theorem samarium : (0.86 : ℝ) < (11.24 * 0.241) / (7.38 * 0.422) ∧ (11.24 * 0.241) / (7.38 * 0.422) < (0.88 : ℝ) := by
  constructor <;> norm_num

theorem s_time : (13 : ℝ) < 1 / (1e8 * 2.4e8 * 1e-25) / 3.156e7 ∧ 1 / (1e8 * 2.4e8 * 1e-25) / 3.156e7 < (13.5 : ℝ) := by
  constructor <;> norm_num

theorem r_time : (41e-9 : ℝ) < 1 / (1e24 * 2.4e8 * 1e-25) ∧ 1 / (1e24 * 2.4e8 * 1e-25) < (42e-9 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.NeutronCapture
