import WikiPhysics.Basic

/-!
# Edward Libbey — the viscosity of glass

* Experimental axiom: softening point (fibre elongation, η = 10^6.6 Pa·s) of NIST SRM 717a,
  719 ± 5 °C (95 % interval of the interlaboratory mean; NIST certificate, information value).
* Theory: the Fulcher (VFT) law fitted to the certified high-temperature data,
  log₁₀η = −2.5602 + 4852.2/(t − 192.462), gives t = 722.17 °C at log η = 6.6 — inside.
* Excluded: an Arrhenius law through the certified end points (880 °C, 1555 °C) gives 670.9 °C.
* Also recorded (stated in the article): the same Fulcher law misses the annealing point
  (525.7 vs 513 ± 6 °C) — the law fails near the glass transition.
* Worked numbers: working point 1065 °C, thermal-shock ΔT for soda-lime glass, fibre bending stress.
-/

namespace WikiPhysics.EdwardLibbey

axiom t_soft : ℝ
axiom t_soft_measured : (pm 719 5).mem t_soft

noncomputable def fulcher (L : ℝ) : ℝ := 192.462 + 4852.2 / (L + 2.5602)

theorem fulcher_within_error_bar : (pm 719 5).mem (fulcher 6.6) := by
  unfold fulcher; constructor
  · change (719:ℝ) - 5 ≤ _; norm_num
  · change _ ≤ (719:ℝ) + 5; norm_num

/-- Arrhenius through (1555 °C, 1.00) and (880 °C, 4.50): B = 3.5/(1/1153.15 − 1/1828.15), A = 1 − B/1828.15. -/
noncomputable def arrB : ℝ := 3.5 / (1 / 1153.15 - 1 / 1828.15)
noncomputable def arrA : ℝ := 1 - arrB / 1828.15
noncomputable def arrhenius (L : ℝ) : ℝ := arrB / (L - arrA) - 273.15

theorem arrhenius_soft : arrhenius 6.6 < 672 := by
  unfold arrhenius arrA arrB; norm_num

theorem arrhenius_excluded : ¬ (pm 719 5).mem (arrhenius 6.6) := by
  have := arrhenius_soft
  rintro ⟨h1, _⟩; change (719:ℝ) - 5 ≤ _ at h1; linarith

/-- The Fulcher extrapolation to the annealing point (log η = 12) misses 513 ± 6 °C. -/
theorem fulcher_annealing_outside : ¬ (pm 513 6).mem (fulcher 12) := by
  unfold fulcher; rintro ⟨_, h2⟩; change _ ≤ (513:ℝ) + 6 at h2; norm_num at h2

/-- Working point (log η = 3): 1065 °C to the nearest degree. -/
theorem working_point : 1065 < fulcher 3 ∧ fulcher 3 < 1066 := by
  unfold fulcher; constructor <;> norm_num

/-- Thermal shock, soda-lime: ΔT = σ(1−ν)/(Eα) with σ = 40 MPa, E = 72 GPa, α = 9e-6, ν = 0.22 → 48.1 K. -/
theorem soda_lime_shock : (48 : ℝ) < 40e6 * (1 - 0.22) / (72e9 * 9e-6) ∧
    (40e6 * (1 - 0.22) / (72e9 * 9e-6) : ℝ) < 48.2 := by
  constructor <;> norm_num

/-- Fibre bending: σ = E d/(2R) = 72e9 · 1e-5/(2e-3) = 360 MPa. -/
theorem fibre_bending : (72e9 : ℝ) * 1e-5 / (2 * 1e-3) = 360e6 := by norm_num

end WikiPhysics.EdwardLibbey
