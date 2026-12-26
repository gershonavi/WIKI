import WikiPhysics.Basic

/-!
# Optical model of the nucleus (המודל האופטי של הגרעין)

* **Experimental axiom (our bar).** Total cross section of 14 MeV neutrons on Pb-208,
  σ_tot ≈ 5.4 b. The bar ±0.2 b is **ours**: it is a rounded value from evaluated data
  libraries, not a single published measurement with its own uncertainty.
* **Exclusion.** The black-disk model, σ_tot = 2π k⁻² Σ_{l=0}^{6} (2l+1) with
  k² = 2 m_n E/(ħc)², gives ≈ 4.56 b; `black_disk_outside_error_bar` proves it lies below
  the bar (the nucleus is partly transparent and has a diffuse edge — the point of the
  optical model). No full optical-model calculation is formalised here.
* **Algebra.** The partial-wave identity |1 − S|² + (1 − |S|²) = 2 − 2 Re S (so that
  σ_el + σ_r = σ_tot); the sum Σ_{l=0}^{6}(2l+1) = 49; the mean free path
  ħc·0.366/(2·7) ≈ 5.16 fm and the tρ estimate W ≈ 20.3 MeV.
-/

namespace WikiPhysics.NuclearOpticalModel

axiom sigma_tot_nPb : ℝ
axiom sigma_tot_nPb_bar : (pm 5.4 0.2).mem sigma_tot_nPb

/-- k² in fm⁻² for a 14 MeV neutron. -/
noncomputable def k_sq : ℝ := 2 * 939.57 * 14 / 197.327 ^ 2

/-- Black-disk total cross section in barn (1 b = 100 fm²). -/
noncomputable def sigma_black : ℝ := 2 * Real.pi * 49 / k_sq / 100

theorem black_disk_outside_error_bar : ¬ (pm 5.4 0.2).mem sigma_black := by
  intro hmem
  have hlo := hmem.1
  have hpi := Real.pi_lt_d4
  have hk : sigma_black = Real.pi * (2 * 49 * 197.327 ^ 2 / (2 * 939.57 * 14) / 100) := by
    unfold sigma_black k_sq; field_simp
  have hval : sigma_black < 4.6 := by
    rw [hk]; nlinarith [Real.pi_pos]
  simp only [pm] at hlo
  linarith

theorem partial_wave_identity (S : ℂ) :
    Complex.normSq (1 - S) + (1 - Complex.normSq S) = 2 - 2 * S.re := by
  simp [Complex.normSq_apply]; ring

theorem black_disk_sum : (Finset.range 7).sum (fun l : ℕ => 2 * l + 1) = 49 := by decide

theorem mean_free_path : (5.15:ℝ) < 197.327 * 0.366 / (2 * 7) ∧ (197.327:ℝ) * 0.366 / (2 * 7) < 5.17 := by
  constructor <;> norm_num

theorem t_rho_W : (20.2:ℝ) < 197.327 * 0.428 * 0.16 * 3 / 2 ∧ (197.327:ℝ) * 0.428 * 0.16 * 3 / 2 < 20.3 := by
  constructor <;> norm_num

end WikiPhysics.NuclearOpticalModel
