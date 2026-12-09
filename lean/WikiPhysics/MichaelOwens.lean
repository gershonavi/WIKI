import WikiPhysics.Basic

/-!
# Michael Joseph Owens — suction gathering and annealing

* Experimental axiom: annealing point (η = 10¹² Pa·s, beam bending) of NIST SRM 717a, 513 ± 6 °C
  (95 % interval of the interlaboratory mean; information value on the NIST certificate).
* Theory: the low-temperature Fulcher fit on the same certificate (beam bending and parallel-plate data),
  log₁₀η = −3.012 + 5495.3/(t − 148.1), gives 514.16 °C — inside. This is a consistency check between
  two kinds of low-temperature measurement, as the article says.
* Excluded: extrapolating the high-temperature fit, −2.5602 + 4852.2/(t − 192.462), gives 525.71 °C.
* Recorded: the same low-temperature fit gives 480.9 °C for the strain point, just above 470 ± 9 °C.
* Worked numbers: Poiseuille Q = π r⁴ Δp/(8 η L), the suction times, the 2.5 s arm cycle,
  the Maxwell time η/G ≈ 33 s at the annealing point.
-/

namespace WikiPhysics.MichaelOwens

axiom t_anneal : ℝ
axiom t_anneal_measured : (pm 513 6).mem t_anneal

noncomputable def fulcherLow (L : ℝ) : ℝ := 148.1 + 5495.3 / (L + 3.012)
noncomputable def fulcherHigh (L : ℝ) : ℝ := 192.462 + 4852.2 / (L + 2.5602)

theorem low_fit_within_error_bar : (pm 513 6).mem (fulcherLow 12) := by
  unfold fulcherLow; constructor
  · change (513:ℝ) - 6 ≤ _; norm_num
  · change _ ≤ (513:ℝ) + 6; norm_num

theorem high_fit_excluded : ¬ (pm 513 6).mem (fulcherHigh 12) := by
  unfold fulcherHigh; rintro ⟨_, h2⟩; change _ ≤ (513:ℝ) + 6 at h2; norm_num at h2

theorem strain_point_just_outside : ¬ (pm 470 9).mem (fulcherLow 13.5) := by
  unfold fulcherLow; rintro ⟨_, h2⟩; change _ ≤ (470:ℝ) + 9 at h2; norm_num at h2

/-- Poiseuille: ∫₀^r (Δp/(4ηL))(r² − s²) 2πs ds = π r⁴ Δp/(8ηL); here the antiderivative check. -/
theorem poiseuille_antiderivative (dp eta L r : ℝ) (hη : eta ≠ 0) (hL : L ≠ 0) :
    dp / (4 * eta * L) * (2 * Real.pi) * (r ^ 2 * r ^ 2 / 2 - r ^ 4 / 4) = Real.pi * r ^ 4 * dp / (8 * eta * L) := by
  field_simp; ring

/-- Suction through a 1.5 cm orifice: 80 cm³ take between 1.2 and 1.21 s (η = 10³, Δp = 10⁵, L = 3 cm). -/
theorem suction_time :
    (1.2 : ℝ) < 80e-6 / (Real.pi * 0.015 ^ 4 * 1e5 / (8 * 1e3 * 0.03)) ∧
    80e-6 / (Real.pi * 0.015 ^ 4 * 1e5 / (8 * 1e3 * 0.03)) < (1.21 : ℝ) := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  have hq : 0 < Real.pi * 0.015 ^ 4 * 1e5 / (8 * 1e3 * 0.03) := by positivity
  constructor
  · rw [lt_div_iff₀ hq]; nlinarith
  · rw [div_lt_iff₀ hq]; nlinarith

/-- Ten arms, 240 bottles per minute: each arm cycles in 2.5 s. -/
theorem arm_cycle : (60 : ℝ) * 10 / 240 = 2.5 := by norm_num

/-- Maxwell time at the annealing point: 10¹² / (3 × 10¹⁰) s. -/
theorem maxwell_anneal : (33 : ℝ) < 1e12 / 3e10 ∧ (1e12 / 3e10 : ℝ) < 34 := by constructor <;> norm_num

end WikiPhysics.MichaelOwens
