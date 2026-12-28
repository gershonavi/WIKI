import WikiPhysics.Basic

/-!
# Bremsstrahlung — קרינת בלימה

* `mass_ratio`: radiated energy ∝ 1/m²: proton 3.37 million times, muon 42 750 times less than the electron (mass ratios typed in).
* `kramers_area`: ∫₀^{ν₀} (ν₀ − ν) dν = ν₀²/2, so the efficiency grows like V.
* `duane_hunt_60kV`; `radiation_length`: E₀ e^{−x/X₀} solves E′ = −E/X₀; `five_lengths`; `cluster_cooling`; `shielding`.

**Experimental axioms** (h/e from the short-wavelength limit of the continuous X-ray spectrum; units 1e−17 erg s/esu, published uncertainties, abstracts of two Caltech theses)
* H. H. Bailey 1941: 1.38054 ± 0.00115; * G. L. Felt 1951: 1.37912 ± 0.00007.
With the exact h, e and 1 C = 2997924580 esu the modern value is 1.37951.
`modern_within_error_bar_1941`: it lies in the first bar. `modern_outside_error_bar_1951`: it lies outside the second, whose error was underestimated; `closer_1951`: still, the second result is closer.

**Not checked:** the time integral of the classical collision, Kramers' law, the Gaunt factor, the Bethe–Heitler formula, radiation lengths (tabulated values).
-/

namespace WikiPhysics.Bremsstrahlung

noncomputable section

theorem mass_ratio : (3.37e6 : ℝ) < 1836.15 ^ 2 ∧ (1836.15 : ℝ) ^ 2 < 3.38e6 ∧ (42700 : ℝ) < 206.768 ^ 2 ∧ (206.768 : ℝ) ^ 2 < 42800 := by
  norm_num

theorem kramers_area (n : ℝ) : ∫ x in (0 : ℝ)..n, (n - x) = n ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub (by simp) (by simp)]
  simp
  ring

theorem duane_hunt_60kV : |h * c / (e * 60000) * 1e12 - (20.66 : ℝ)| < 0.01 := by
  unfold h c e; rw [abs_lt]; constructor <;> norm_num

theorem radiation_length (E0 X x : ℝ) :
    HasDerivAt (fun y : ℝ => E0 * Real.exp (-y / X)) (-(E0 * Real.exp (-x / X)) / X) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y / X) (-1 / X) x := ((hasDerivAt_id' x).neg).div_const X
  have h2 := h1.exp.const_mul E0
  convert h2 using 1
  ring

theorem shower_generations : (2 : ℝ) ^ 7 < 1000 / 7.4 ∧ (1000 / 7.4 : ℝ) < 2 ^ 8 := by constructor <;> norm_num

theorem shielding : (82 * 1.7 / 3000 : ℝ) < 0.047 ∧ (6 * 1.7 / 3000 : ℝ) < 0.0035 := by constructor <;> norm_num

theorem cluster_cooling : (2.4e18 : ℝ) < 3 * 1e-3 * 1.380649e-16 * 1e8 / (1.4e-27 * 1e-6 * 1e4 * 1.2) ∧
    (3 * 1e-3 * 1.380649e-16 * 1e8 / (1.4e-27 * 1e-6 * 1e4 * 1.2) : ℝ) < 2.5e18 := by constructor <;> norm_num

/-- h/e in 1e−17 erg s/esu: h·1e7 erg s over e·2997924580 esu -/
def hOverE : ℝ := h * 1e7 / (e * 2997924580) * 1e17

theorem hOverE_value : (1.37951 : ℝ) < hOverE ∧ hOverE < (1.37952 : ℝ) := by
  unfold hOverE h e; constructor <;> norm_num

axiom he_1941 : ℝ
axiom he_1941_bar : (pm 1.38054 0.00115).mem he_1941
axiom he_1951 : ℝ
axiom he_1951_bar : (pm 1.37912 0.00007).mem he_1951

theorem modern_within_error_bar_1941 : (pm 1.38054 0.00115).mem hOverE := by
  obtain ⟨a, b⟩ := hOverE_value
  constructor
  · show (1.38054 - 0.00115 : ℝ) ≤ hOverE
    linarith
  · show hOverE ≤ (1.38054 + 0.00115 : ℝ)
    linarith

theorem modern_outside_error_bar_1951 : ¬ (pm 1.37912 0.00007).mem hOverE := by
  intro ⟨_, b⟩
  have b' : hOverE ≤ (1.37912 + 0.00007 : ℝ) := b
  have := hOverE_value.1
  linarith

theorem closer_1951 : hOverE - 1.37912 < 1.38054 - hOverE := by
  obtain ⟨a, b⟩ := hOverE_value
  linarith

end

end WikiPhysics.Bremsstrahlung
