import WikiPhysics.Basic

/-!
# History of geophysics — weighing the Earth

* Experimental axiom: Cavendish's mean density of the Earth (1798, as commonly reanalysed),
  5.448 ± 0.033 g/cm³.
* Theory today: ρ = 3 GM⊕/(4π G R³), with GM⊕ = 3.986004418e14 m³/s², G = 6.6743e-11 and
  R = 6371008.8 m, about 5.5134 g/cm³. This is 1.97 standard deviations above Cavendish, so the statement is
  made honestly at the two-sigma level: `modern_within_error_bar` uses the window 5.448 ± 0.066.
* Excluded: a homogeneous Earth with the density of surface rocks (2.7 g/cm³), even at three sigma.
* Worked numbers: Eratosthenes (50 × 5000 stadia), and the S−P distance formula.
-/

namespace WikiPhysics.HistoryOfGeophysics

axiom rhoCav : ℝ
axiom rhoCav_measured : (pm 5.448 0.033).mem rhoCav

noncomputable def rhoModern : ℝ :=
  3 * 3.986004418e14 / (4 * Real.pi * 6.6743e-11 * 6371008.8 ^ 3) / 1000

lemma rhoModern_bounds : 5.513 < rhoModern ∧ rhoModern < 5.514 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hd : 0 < 4 * Real.pi * 6.6743e-11 * 6371008.8 ^ 3 := by positivity
  unfold rhoModern
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hd]; nlinarith

theorem modern_within_error_bar : (pm 5.448 0.066).mem rhoModern := by
  obtain ⟨a, b⟩ := rhoModern_bounds
  constructor
  · change (5.448:ℝ) - 0.066 ≤ _; linarith
  · change _ ≤ (5.448:ℝ) + 0.066; linarith

/-- The modern value lies outside the one-sigma bar of Cavendish (it is a ~2σ agreement). -/
theorem not_within_one_sigma : ¬ (pm 5.448 0.033).mem rhoModern := by
  obtain ⟨a, _⟩ := rhoModern_bounds
  rintro ⟨_, h⟩
  change _ ≤ (5.448:ℝ) + 0.033 at h
  linarith

theorem surface_rock_excluded : ¬ (pm 5.448 (3 * 0.033)).mem (2.7 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Cavendish's value is at least 2 times the density of surface rock: the interior is dense. -/
theorem dense_interior : 2 * 2.7 < rhoCav := by
  obtain ⟨h, _⟩ := rhoCav_measured
  change (5.448:ℝ) - 0.033 ≤ rhoCav at h
  linarith

/-- Eratosthenes: 7.2° is 1/50 of a circle; 50 × 5000 stadia at 157.5 m and 185 m. -/
theorem eratosthenes : (360 : ℝ) / 7.2 = 50 ∧ (50 * 5000 * 157.5 : ℝ) = 39375000 ∧
    (50 * 5000 * 185 : ℝ) = 46250000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- S−P: 60 s with vP = 6.0, vS = 3.5 km/s gives 504 km, and the formula inverts the travel times. -/
theorem s_minus_p (d vp vs : ℝ) (hp : 0 < vp) (hs : 0 < vs) (hlt : vs < vp) :
    d = (d / vs - d / vp) * (vp * vs / (vp - vs)) := by
  have h0 : vp - vs ≠ 0 := by linarith
  have h1 : vs ≠ 0 := ne_of_gt hs
  have h2 : vp ≠ 0 := ne_of_gt hp
  rw [div_sub_div _ _ h1 h2]
  field_simp
  ring

theorem s_minus_p_example : (60 : ℝ) * (6.0 * 3.5 / (6.0 - 3.5)) = 504 := by norm_num

end WikiPhysics.HistoryOfGeophysics
