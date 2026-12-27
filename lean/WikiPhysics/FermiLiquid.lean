import WikiPhysics.Basic

/-!
# Fermi liquid — נוזל פרמי

Checks of the derivations and worked numbers in the article.

Free Fermi gas:
* `fermi_count`: `N = 2·(4/3)πk³/((2π)³/V)` gives `N/V = k³/(3π²)`;
* `dispersion_deriv`: `d/dk (ħ²k²/2m) = ħ²k/m`; `dos_chain`: `(k²/π²)·(m/(ħ²k)) = mk/(π²ħ²)`.

Landau theory:
* `mstar_from_backflow`: `ħk/m = ħk/m* + (ħk/m*)·F₁ˢ/3` (stated divided by ħk) implies `m*/m = 1 + F₁ˢ/3`;
* `sound_speed_formula`: `n²/(m n N(0)) · (1 + F₀ˢ)/(m*/m) = ħ²k_F²(1 + F₀ˢ)/(3 m m*)` with
  `N(0) = m k_F/(π²ħ²)`, `n = k_F³/(3π²)`;
* `wilson_ratio`: `((m*/m)/(1 + F₀ᵃ)) / (m*/m) = 1/(1 + F₀ᵃ)`;
* `phase_space`: `∫_{−ε}^{0} (ε + x) dx = ε²/2` (the triangle of allowed final states).

Helium-3 worked example (molar volume 36.84 cm³/mol, atomic mass 3.0160293 u, ħ rounded to 1.054571817e-34,
Landau parameters m*/m = 2.76, F₀ˢ = 9.15, F₀ᵃ = −0.695: all quoted from memory):
* `n_He3`, `kF_bounds` (any k > 0 with k³ = 3π²n lies in (7.84, 7.86)·10⁹ m⁻¹), `TF_He3` (T_F ∈ (4.95, 4.96) K
  at k_F = 7.85·10⁹ m⁻¹), `TFstar`, `gamma_He3` (C/RT = π²/(2T_F*) ∈ (2.74, 2.76) K⁻¹), `F1s_He3`, `chi_He3`,
  `kappa_He3`, `wilson_He3`, `vF_He3`, `sound_He3` (c₁² ∈ (182.5², 183.5²) m²/s²).
* `lifetime_example`: 0.01²/5 = 2·10⁻⁵ eV, which is 1/500 of 0.01 eV; 1²/5 = 0.2.

**Experimental axiom (our bar).** The measured Landau parameter F₀ᵃ of liquid ³He at low pressure,
taken as −0.695 with a bar of ±0.025 that is ours (it covers the spread of values quoted in the literature as we
remember it, not a published uncertainty). `pomeranchuk_stable`: the measured value satisfies the Pomeranchuk
condition F₀ᵃ > −1 (no ferromagnetic instability); `wilson_within`: the Wilson ratio 1/(1 + F₀ᵃ) then lies in
(3.0, 3.6).
-/

namespace WikiPhysics.FermiLiquid

open Real

noncomputable section

/-! ## Free Fermi gas -/

theorem fermi_count (k V : ℝ) (hV : V ≠ 0) :
    (2 * (4 / 3 * π * k ^ 3) / ((2 * π) ^ 3 / V)) / V = k ^ 3 / (3 * π ^ 2) := by
  have := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem dispersion_deriv (hb m k : ℝ) :
    HasDerivAt (fun q => hb ^ 2 * q ^ 2 / (2 * m)) (hb ^ 2 * k / m) k := by
  have h := ((hasDerivAt_pow 2 k).const_mul (hb ^ 2)).div_const (2 * m)
  convert h using 1
  by_cases hm : m = 0
  · simp [hm]
  · first | (field_simp; ring) | (norm_num; field_simp; ring) | (simp; field_simp; ring) | (norm_num; field_simp)

theorem dos_chain (hb m k : ℝ) (hb0 : hb ≠ 0) (hk : k ≠ 0) :
    k ^ 2 / π ^ 2 * (m / (hb ^ 2 * k)) = m * k / (π ^ 2 * hb ^ 2) := by
  have := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

/-! ## Landau theory -/

/-- The backflow relation divided by ħk: `1/m = 1/m* + (1/m*)·F₁ˢ/3`, hence `m*/m = 1 + F₁ˢ/3`. -/
theorem mstar_from_backflow (m ms F1 : ℝ) (hm : m ≠ 0) (hms : ms ≠ 0)
    (h : 1 / m = 1 / ms + 1 / ms * (F1 / 3)) : ms / m = 1 + F1 / 3 := by
  have e : ms / m = ms * (1 / m) := by ring
  rw [e, h]
  first | (field_simp; ring) | field_simp

theorem sound_speed_formula (m ms k hb F0 : ℝ) (hm : m ≠ 0) (hms : ms ≠ 0) (hk : k ≠ 0) (hb0 : hb ≠ 0) :
    (k ^ 3 / (3 * π ^ 2)) ^ 2 / (m * (k ^ 3 / (3 * π ^ 2)) * (m * k / (π ^ 2 * hb ^ 2))) *
      ((1 + F0) / (ms / m)) = hb ^ 2 * k ^ 2 * (1 + F0) / (3 * m * ms) := by
  have := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem wilson_ratio (r F : ℝ) (hr : r ≠ 0) (hF : 1 + F ≠ 0) : (r / (1 + F)) / r = 1 / (1 + F) := by
  first | (field_simp; ring) | field_simp

theorem phase_space (ε : ℝ) : ∫ x in -ε..0, (ε + x) = ε ^ 2 / 2 := by
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_const, integral_id]
  first | (simp; ring) | simp | ring

/-! ## Helium-3 -/

/-- Number density of liquid ³He, m⁻³ (molar volume 36.84 cm³/mol). -/
def nHe : ℝ := 6.02214076e23 / 36.84e-6
/-- Mass of a ³He atom, kg. -/
def m3 : ℝ := 3.0160293 * 1.66053907e-27
/-- ħ, J·s (h/2π rounded). -/
def hbar : ℝ := 1.054571817e-34

theorem n_He3 : 1.634e28 < nHe ∧ nHe < 1.636e28 := by
  unfold nHe; constructor <;> norm_num

theorem kF_bounds (k : ℝ) (hk : 0 < k) (h : k ^ 3 = 3 * π ^ 2 * nHe) : 7.84e9 < k ∧ k < 7.86e9 := by
  have p1 := Real.pi_gt_d4; have p2 := Real.pi_lt_d4
  have q1 : 9.869 < π ^ 2 := by nlinarith
  have q2 : π ^ 2 < 9.8697 := by nlinarith
  obtain ⟨n1, n2⟩ := n_He3
  constructor
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ hk.le hc 3
    rw [h] at this
    nlinarith
  · by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7.86e9) hc 3
    rw [h] at this
    nlinarith

theorem TF_He3 : 4.95 * (2 * m3 * kB) < hbar ^ 2 * (7.85e9 : ℝ) ^ 2 ∧
    hbar ^ 2 * (7.85e9 : ℝ) ^ 2 < 4.96 * (2 * m3 * kB) := by
  unfold m3 hbar; constructor <;> norm_num [kB]

theorem TFstar : 1.79 < (4.9556 : ℝ) / 2.76 ∧ (4.9556 : ℝ) / 2.76 < 1.80 := by
  constructor <;> norm_num

theorem gamma_He3 : 2.74 < π ^ 2 / (2 * 1.7955) ∧ π ^ 2 / (2 * 1.7955) < 2.76 := by
  have p1 := Real.pi_gt_d4; have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem F1s_He3 : 3 * ((2.76 : ℝ) - 1) = 5.28 := by norm_num

theorem chi_He3 : 9.04 < (2.76 : ℝ) / (1 + -0.695) ∧ (2.76 : ℝ) / (1 + -0.695) < 9.06 := by
  constructor <;> norm_num

theorem kappa_He3 : 0.271 < (2.76 : ℝ) / (1 + 9.15) ∧ (2.76 : ℝ) / (1 + 9.15) < 0.273 := by
  constructor <;> norm_num

theorem wilson_He3 : 3.27 < (1 : ℝ) / (1 + -0.695) ∧ (1 : ℝ) / (1 + -0.695) < 3.29 := by
  constructor <;> norm_num

theorem vF_He3 : 59.5 * (2.76 * m3) < hbar * 7.85e9 ∧ hbar * 7.85e9 < 60.5 * (2.76 * m3) := by
  unfold m3 hbar; constructor <;> norm_num

/-- c₁² = (ħk_F)²(1 + F₀ˢ)/(3 m m*) at k_F = 7.85e9 m⁻¹ lies between 182.5² and 183.5² m²/s². -/
theorem sound_He3 :
    (182.5 : ℝ) ^ 2 * (3 * m3 * (2.76 * m3)) < (hbar * 7.85e9) ^ 2 * (1 + 9.15) ∧
    (hbar * 7.85e9) ^ 2 * (1 + 9.15) < (183.5 : ℝ) ^ 2 * (3 * m3 * (2.76 * m3)) := by
  unfold m3 hbar; constructor <;> norm_num

theorem lifetime_example :
    (0.01 : ℝ) ^ 2 / 5 = 2e-5 ∧ (0.01 : ℝ) / 2e-5 = 500 ∧ (1 : ℝ) ^ 2 / 5 = 0.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-! ## Measured F₀ᵃ and Pomeranchuk stability -/

/-- Landau parameter F₀ᵃ of liquid ³He at low pressure (measured). -/
axiom F0a_measured : ℝ
/-- −0.695 ± 0.025: the bar is ours, not a published uncertainty. -/
axiom F0a_bar : (pm (-0.695) 0.025).mem F0a_measured

theorem pomeranchuk_stable : -1 < F0a_measured := by
  have h := F0a_bar
  have h1 : (-0.695 : ℝ) - 0.025 ≤ F0a_measured := h.1
  linarith

theorem wilson_within : 3.0 < 1 / (1 + F0a_measured) ∧ 1 / (1 + F0a_measured) < 3.6 := by
  have h := F0a_bar
  have h1 : (-0.695 : ℝ) - 0.025 ≤ F0a_measured := h.1
  have h2 : F0a_measured ≤ (-0.695 : ℝ) + 0.025 := h.2
  have hp : 0 < 1 + F0a_measured := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

end

end WikiPhysics.FermiLiquid
