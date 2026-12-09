import WikiPhysics.Basic

/-!
# Lawrence Saint — why gold makes glass red

* Experimental bar: the surface-plasmon absorption band of gold-ruby (soda-lime) glass lies at 520–550 nm
  (literature spread: "around 530 nm" for gold in glass; ~550 nm for laser-implanted particles).
  This is a spread of reported band positions, not a single measurement's error bar — stated in the article.
* Theory: quasi-static (Fröhlich) resonance with the Drude + ε∞ model of bulk gold
  (ε∞ = 9.84, ħω_p = 9.03 eV), ħω = ħω_p/√(ε∞ + 2n²), n = 1.52 → λ ≈ 522 nm — inside.
* Excluded: free electrons only (ε∞ = 1) → λ ≈ 326 nm (ultraviolet).
* Worked numbers: the Fröhlich condition from the sphere's internal field, the water value (≈ 502 nm).
-/

namespace WikiPhysics.LawrenceSaint

/-- Band position in nm. -/
axiom lam_band : ℝ
axiom lam_band_measured : (Bar.mk 520 550).mem lam_band

/-- Internal field factor 3ε_m/(ε + 2ε_m): the denominator vanishes exactly at ε = −2ε_m. -/
theorem frohlich (em : ℝ) : (-2 * em) + 2 * em = 0 := by ring

/-- λ = hc/ħω with ħω = ħω_p/√(ε∞ + 2n²): λ = 1239.84 √(ε∞ + 2n²)/ħω_p. -/
noncomputable def lamRes (einf n : ℝ) : ℝ := 1239.84 * Real.sqrt (einf + 2 * n ^ 2) / 9.03

theorem glass_sqrt : (3.802 : ℝ) < Real.sqrt (9.84 + 2 * 1.52 ^ 2) ∧ Real.sqrt (9.84 + 2 * 1.52 ^ 2) < 3.804 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem drude_within_error_bar : (Bar.mk 520 550).mem (lamRes 9.84 1.52) := by
  obtain ⟨h1, h2⟩ := glass_sqrt
  unfold lamRes; constructor
  · change (520:ℝ) ≤ _; rw [le_div_iff₀ (by norm_num)]; nlinarith
  · change _ ≤ (550:ℝ); rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem free_electron_excluded : ¬ (Bar.mk 520 550).mem (lamRes 1 1.52) := by
  have h : Real.sqrt (1 + 2 * 1.52 ^ 2) < 2.38 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold lamRes; rintro ⟨h1, _⟩
  change (520:ℝ) ≤ _ at h1
  rw [le_div_iff₀ (by norm_num)] at h1; nlinarith

/-- Gold in water (n = 1.333): λ between 502 and 503 nm. -/
theorem water_value : 502 < lamRes 9.84 1.333 ∧ lamRes 9.84 1.333 < 503 := by
  have h1 : (3.6562 : ℝ) < Real.sqrt (9.84 + 2 * 1.333 ^ 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt (9.84 + 2 * 1.333 ^ 2) < 3.6598 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold lamRes; constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.LawrenceSaint
