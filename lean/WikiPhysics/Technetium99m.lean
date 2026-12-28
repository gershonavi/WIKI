import WikiPhysics.Basic

/-!
# Technetium-99m (טכנציום-99m)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `bateman`: `N₂(t) = N₀ f λ₁/(λ₂-λ₁)·(e^{-λ₁t} - e^{-λ₂t})` solves `N₂' = f λ₁ N₁ - λ₂ N₂` with `N₂(0) = 0`;
* `equilibrium_factor`: `λ₂/(λ₂-λ₁) = T₁/(T₁-T₂)`;
* `effective`: rates add, `1/T_e = 1/T_p + 1/T_b`.

Numbers: time of the maximum (between 21.9 h and 22.95 h), mass of 740 MBq (3.8 ng), leftover Tc-99, gamma wavelength,
Weisskopf estimate for the 2.17 keV transition.

Experiment (axioms):
* `gammaYield` with `gammaYield_bar`: 89.0 photons of 140.5 keV per 100 decays (ENSDF evaluation). The bar `±0.5` is **ours**.
  `yield_within_error_bar` derives it from the share of decays through the 140.5 keV level (0.99) and the tabulated
  conversion coefficients. The evaluation itself uses such coefficients, so this checks consistency, not independence.
* `halfLife` with `halfLife_bar`: `6.0072 ± 0.0009 h` (ENSDF; the bar is **published**).
  `no_conversion_outside_error_bar`: if the 2.17 keV step could only emit photons, the half-life estimate would be far
  outside the bar.

Not checked here: the shell structure, the values of the conversion coefficients, medical doses.
-/

namespace WikiPhysics.Technetium99m

noncomputable section

open Real

/-! ## Generator -/

theorem bateman (N f l₁ l₂ t : ℝ) (h : l₂ - l₁ ≠ 0) :
    HasDerivAt (fun t => N * f * l₁ / (l₂ - l₁) * (exp (-l₁ * t) - exp (-l₂ * t)))
      (f * l₁ * (N * exp (-l₁ * t)) - l₂ * (N * f * l₁ / (l₂ - l₁) * (exp (-l₁ * t) - exp (-l₂ * t)))) t := by
  have d : ∀ k : ℝ, HasDerivAt (fun t : ℝ => exp (-k * t)) (-k * exp (-k * t)) t := by
    intro k
    have h0 : HasDerivAt (fun t : ℝ => -k * t) (-k) t := by
      simpa using (hasDerivAt_id t).const_mul (-k)
    convert h0.exp using 1; ring
  have g := ((d l₁).sub (d l₂)).const_mul (N * f * l₁ / (l₂ - l₁))
  convert g using 1
  generalize exp (-l₁ * t) = u
  generalize exp (-l₂ * t) = v
  field_simp
  ring

theorem bateman_start (N f l₁ l₂ : ℝ) :
    N * f * l₁ / (l₂ - l₁) * (exp (-l₁ * 0) - exp (-l₂ * 0)) = 0 := by simp

theorem equilibrium_factor (L T₁ T₂ : ℝ) (hL : L ≠ 0) (h1 : T₁ ≠ 0) (h2 : T₂ ≠ 0) (h : T₁ - T₂ ≠ 0) :
    L / T₂ / (L / T₂ - L / T₁) = T₁ / (T₁ - T₂) := by
  have e : L / T₂ - L / T₁ = L * (T₁ - T₂) / (T₂ * T₁) := by field_simp
  rw [e]
  first | (field_simp; ring) | field_simp

theorem factor_value : (1.1002 : ℝ) < 65.94 / (65.94 - 6.0072) ∧ (65.94 / (65.94 - 6.0072) : ℝ) < (1.1003 : ℝ) ∧
    (0.96 : ℝ) < 0.875 * (65.94 / (65.94 - 6.0072)) ∧ (0.875 * (65.94 / (65.94 - 6.0072)) : ℝ) < (0.97 : ℝ) := by
  norm_num

/-- time of the maximum, `t = ln(T₁/T₂) / (ln 2·(1/T₂ - 1/T₁))`. -/
def tmax : ℝ := log (65.94 / 6.0072) / (log 2 * (1 / 6.0072 - 1 / 65.94))

theorem tmax_value : (21.9 : ℝ) < tmax ∧ tmax < (22.95 : ℝ) := by
  have e1 := exp_one_gt_d9; have e2 := exp_one_lt_d9
  have hp := exp_pos 1
  have a : exp 1 ^ 23 < ((65.94 : ℝ) / 6.0072) ^ 10 :=
    lt_trans (pow_lt_pow_left₀ e2 hp.le (by norm_num)) (by norm_num)
  have b : ((65.94 : ℝ) / 6.0072) ^ 5 < exp 1 ^ 12 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ e1 (by norm_num) (by norm_num))
  have a' := log_lt_log (pow_pos hp 23) a
  have b' := log_lt_log (by positivity) b
  rw [log_pow, log_pow, log_exp] at a' b'
  push_cast at a' b'
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have hd : 0 < log 2 * (1 / 6.0072 - 1 / 65.94) := by
    apply mul_pos (by linarith); norm_num
  unfold tmax
  generalize log ((65.94 : ℝ) / 6.0072) = s at a' b' ⊢
  constructor
  · rw [lt_div_iff₀ hd]; norm_num at a' b' ⊢; linarith
  · rw [div_lt_iff₀ hd]; norm_num at a' b' ⊢; linarith

/-! ## Quantities -/

/-- after 24 h (four half-lives) 1/16 remains; the exact half-life of 6.0072 h changes this only slightly. -/
theorem one_day : ((1 : ℝ) / 2) ^ 4 = 0.0625 := by norm_num

/-- mass of 740 MBq in nanograms: `A·T/(ln 2)·M/N_A`. -/
theorem mass_740 : (3.78 : ℝ) < 7.4e8 * (6.0072 * 3600) / log 2 * 98.906 / 6.02214e23 * 1e9 ∧
    7.4e8 * (6.0072 * 3600) / log 2 * 98.906 / 6.02214e23 * 1e9 < (3.80 : ℝ) := by
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have hl : 0 < log 2 := by linarith
  have e : 7.4e8 * (6.0072 * 3600) / log 2 * 98.906 / 6.02214e23 * 1e9
      = (7.4e8 * (6.0072 * 3600) * 98.906 / 6.02214e23 * 1e9 : ℝ) / log 2 := by ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ hl]; norm_num at l1 l2 ⊢; linarith
  · rw [div_lt_iff₀ hl]; norm_num at l1 l2 ⊢; linarith

/-- activity of the Tc-99 left by 740 MBq: ratio of half-lives, about 2.4 Bq. -/
theorem leftover : (2.40 : ℝ) < 7.4e8 * (6.0072 / (211100 * 8766)) ∧
    (7.4e8 * (6.0072 / (211100 * 8766)) : ℝ) < (2.41 : ℝ) := by norm_num

/-- wavelength of the 140.511 keV photon: 8.82 pm. -/
theorem wavelength : (8.82e-12 : ℝ) < h * c / (140511 * e) ∧ h * c / (140511 * e) < (8.83e-12 : ℝ) := by
  unfold h c e; norm_num

theorem effective (Tp Tb : ℝ) (h1 : 0 < Tp) (h2 : 0 < Tb) :
    1 / (Tp * Tb / (Tp + Tb)) = 1 / Tp + 1 / Tb := by
  have h3 : Tp + Tb ≠ 0 := by positivity
  field_simp
  ring

/-! ## Decay scheme -/

axiom gammaYield : ℝ
axiom gammaYield_bar : (pm 0.890 0.005).mem gammaYield

theorem yield_within_error_bar :
    (pm 0.890 0.005).mem (0.99 / (1 + (0.0988 + 0.0120 + 0.00218 + 0.000345 + 0.0000222))) := by
  constructor
  · show (0.890 - 0.005 : ℝ) ≤ _; norm_num
  · show _ ≤ (0.890 + 0.005 : ℝ); norm_num

axiom halfLife : ℝ
/-- hours -/
axiom halfLife_bar : (pm 6.0072 0.0009).mem halfLife

/-- Weisskopf rate (1/s) of an E3 photon, `34 A² E⁷`, `E` in MeV. -/
def wE3 (A E : ℝ) : ℝ := 34 * A ^ 2 * E ^ 7

theorem wE3_value : (7.6e-14 : ℝ) < wE3 99 0.0021726 ∧ wE3 99 0.0021726 < (7.62e-14 : ℝ) := by
  unfold wE3; norm_num

theorem no_conversion_outside_error_bar : halfLife < log 2 / wE3 99 0.0021726 / 3600 := by
  have b : halfLife ≤ (6.0072 + 0.0009 : ℝ) := halfLife_bar.2
  obtain ⟨w1, w2⟩ := wE3_value
  have l1 := log_two_gt_d9
  have hw : 0 < wE3 99 0.0021726 := by linarith
  have : (6.01 : ℝ) < log 2 / wE3 99 0.0021726 / 3600 := by
    rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hw]
    norm_num at l1 w2 ⊢
    linarith
  linarith

end

end WikiPhysics.Technetium99m
