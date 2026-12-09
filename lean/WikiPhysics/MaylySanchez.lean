import WikiPhysics.Basic

/-!
# Mayly Sánchez — one Δm²₃₂ for muon and electron flavours

* Experimental axiom: NOvA, Δm²₃₂ = (2.41 ± 0.07) × 10⁻³ eV² (normal ordering;
  M. A. Acero et al., Phys. Rev. D 106, 032004 (2022)).
* Theory (three-flavour oscillation): the same Δm²₃₂ governs ν̄_e disappearance at reactors.
  Daya Bay's independent value 2.466 × 10⁻³ eV² (Phys. Rev. Lett. 130, 161802 (2023)) lies inside NOvA's bar.
* Excluded: the solar splitting Δm²₂₁ = 7.53 × 10⁻⁵ eV² and an LSND-scale 1 eV² as the atmospheric splitting.
* Worked numbers: the 1.267 conversion constant, the first-maximum energy 1.57 GeV at 810 km,
  and the 0.61σ pull between NOvA and Daya Bay.
-/

namespace WikiPhysics.MaylySanchez

/-- Δm²₃₂ in units of 10⁻³ eV². -/
axiom dm32 : ℝ
axiom dm32_measured : (pm 2.41 0.07).mem dm32

/-- Three-flavour prediction: the reactor (ν̄_e) value of the same parameter. -/
def dm32_reactor : ℝ := 2.466

theorem reactor_within_error_bar : (pm 2.41 0.07).mem dm32_reactor := by
  constructor <;> norm_num [dm32_reactor]

theorem solar_splitting_excluded : ¬ (pm 2.41 0.07).mem 0.0753 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem lsnd_scale_excluded : ¬ (pm 2.41 0.07).mem 1000 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- 1 eV² · 1 km / (4 ħc · 1 GeV) with ħc = 1.97327 × 10⁸ eV·fm, 1 km = 10¹⁸ fm. -/
theorem conversion_constant : (1.2669 : ℝ) < 1e18 / (4 * 1.97327e8 * 1e9) ∧
    (1e18 / (4 * 1.97327e8 * 1e9) : ℝ) < 1.2670 := by
  constructor <;> norm_num

/-- First oscillation maximum at L = 810 km: E = 1.267 · 2.41e-3 · 810 / (π/2) ∈ (1.57, 1.58) GeV. -/
theorem nova_first_maximum :
    (1.57 : ℝ) < 1.267 * 2.41e-3 * 810 / (Real.pi / 2) ∧
    1.267 * 2.41e-3 * 810 / (Real.pi / 2) < (1.58 : ℝ) := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  have hp : 0 < Real.pi / 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Pull between Daya Bay and NOvA: 0.056 / √(0.06² + 0.07²) < 0.62, i.e. well under 1σ. -/
theorem pull_small : (0.056 : ℝ) < 0.62 * Real.sqrt (0.06 ^ 2 + 0.07 ^ 2) := by
  have h : (0.0920 : ℝ) < Real.sqrt (0.06 ^ 2 + 0.07 ^ 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  nlinarith

end WikiPhysics.MaylySanchez
