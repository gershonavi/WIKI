import WikiPhysics.Basic

/-!
# Magnetic mirror (מראה מגנטית)

Checks of the derivations and worked numbers in the article.

No experimental axiom: the article derives the mirror physics (magnetic moment, reflection
condition, loss cone, ambipolar plug potential, dipole mirror ratio) and illustrates it with
design numbers (coil geometry, a chosen temperature), not with a measured quantity that the
theory predicts. Performance records quoted in the article (β ≈ 0.6 in the GDT, nT values of
2XII/2XIIB) are history, not predictions, so they are not axiomatised.

* `moment_of_gyration`: the gyrating particle is a current loop I = qΩ/(2π) of area π r_L²,
  with Ω = qB/m and r_L = v⊥/Ω; its moment I·π r_L² equals m v⊥²/(2B).
* `reflection_point`: with μ and the energy conserved, v∥² = v² − v⊥₀² B/B₀ vanishes exactly
  at B = B₀ v²/v⊥₀² = B₀/sin²θ₀.
* `trapped_iff`: the reflection field B₀/s (s = sin²θ₀) is at most R·B₀ iff s ≥ 1/R.
* `loss_fraction_R4`: for R = 4 the loss-cone fraction of an isotropic distribution,
  1 − √(1 − 1/R), lies in (0.1339, 0.1340).
* `bottle_ratio`: for two coils of radius a = 0.5 m at z = ±1 m the on-axis mirror ratio
  B(d)/B(0) = (a⁻³ + (a² + 4d²)^{−3/2}) / (2 (a² + d²)^{−3/2}) lies in (5.66, 5.68);
  `bottle_center_field`: with NI = 1 MA-turn and μ₀ = 4π × 10⁻⁷, B(0) ∈ (0.2247, 0.2249) T.
* `plug_potential`: the Boltzmann-electron plug potential T_e ln(n_p/n_c) for T_e = 1 keV and a
  density ratio 10 lies in (2.302, 2.303) kV.
* `dipole_ratio_L4`: for the dipole field line L = 4 (foot at cos²λ = 1/4) the ratio
  B_foot/B_eq = √(1 + 3 sin²λ)/cos⁶λ = 32√13 lies in (115.37, 115.38).
* `gyroradius_sq`: a 10 keV proton in 1 T has r_L² = 2mE/(qB)² ∈ (2.08, 2.10) × 10⁻⁴ m².
-/

namespace WikiPhysics.MagneticMirror

noncomputable section

theorem moment_of_gyration (q B m v : ℝ) (hq : q ≠ 0) (hB : B ≠ 0) (hm : m ≠ 0) :
    (q * (q * B / m) / (2 * Real.pi)) * (Real.pi * (v / (q * B / m)) ^ 2) = m * v ^ 2 / (2 * B) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem reflection_point (v vp0 B0 B : ℝ) (hB0 : 0 < B0) (hvp : 0 < vp0) :
    v ^ 2 - vp0 ^ 2 * B / B0 = 0 ↔ B = B0 * v ^ 2 / vp0 ^ 2 := by
  have h1 : B0 ≠ 0 := hB0.ne'
  have h2 : vp0 ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    have h' : v ^ 2 = vp0 ^ 2 * B / B0 := sub_eq_zero.mp h
    rw [eq_div_iff h1] at h'
    rw [eq_div_iff h2]
    linear_combination -h'
  · intro h
    rw [h]
    first | (field_simp; ring) | field_simp

theorem trapped_iff (B0 R s : ℝ) (hB0 : 0 < B0) (hR : 0 < R) (hs : 0 < s) :
    B0 / s ≤ R * B0 ↔ 1 / R ≤ s := by
  rw [div_le_iff₀ hs, div_le_iff₀ hR]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem loss_fraction_R4 :
    (0.1339 : ℝ) < 1 - Real.sqrt (1 - 1 / 4) ∧ 1 - Real.sqrt (1 - 1 / 4) < 0.1340 := by
  have e : (1 : ℝ) - 1 / 4 = 0.75 := by norm_num
  rw [e]
  have lo : (0.86601 : ℝ) ≤ Real.sqrt 0.75 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hi : Real.sqrt 0.75 ≤ (0.86603 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  constructor <;> linarith

theorem sqrt125 : (1.1180 : ℝ) ≤ Real.sqrt 1.25 ∧ Real.sqrt 1.25 ≤ 1.1181 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem sqrt425 : (2.0615 : ℝ) ≤ Real.sqrt 4.25 ∧ Real.sqrt 4.25 ≤ 2.0616 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- On-axis mirror ratio for a = 0.5, d = 1 (x^{−3/2} written as 1/(x√x)). -/
def ratio : ℝ := (1 / 0.5 ^ 3 + 1 / (4.25 * Real.sqrt 4.25)) / (2 / (1.25 * Real.sqrt 1.25))

theorem bottle_ratio : (5.66 : ℝ) < ratio ∧ ratio < 5.68 := by
  obtain ⟨a1, a2⟩ := sqrt125
  obtain ⟨b1, b2⟩ := sqrt425
  have ht1 : (0.1141 : ℝ) < 1 / (4.25 * Real.sqrt 4.25) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have ht2 : 1 / (4.25 * Real.sqrt 4.25) < (0.1142 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hr : ratio = (8 + 1 / (4.25 * Real.sqrt 4.25)) * (1.25 * Real.sqrt 1.25) / 2 := by
    unfold ratio
    rw [div_div_eq_mul_div]
    first | norm_num | (norm_num; ring_nf) | ring_nf
  rw [hr]
  generalize 1 / (4.25 * Real.sqrt 4.25) = t at ht1 ht2
  generalize Real.sqrt 1.25 = s1 at a1 a2
  constructor
  · nlinarith [mul_pos (by linarith : (0:ℝ) < t - 0.1141) (by linarith : (0:ℝ) < s1 - 1.1179)]
  · nlinarith [mul_pos (by linarith : (0:ℝ) < 0.1142 - t) (by linarith : (0:ℝ) < 1.1182 - s1)]

theorem bottle_center_field :
    (0.2247 : ℝ) < 4 * Real.pi * 1e-7 * 1e6 * 0.5 ^ 2 / 2 * (2 / (1.25 * Real.sqrt 1.25)) ∧
    4 * Real.pi * 1e-7 * 1e6 * 0.5 ^ 2 / 2 * (2 / (1.25 * Real.sqrt 1.25)) < (0.2249 : ℝ) := by
  obtain ⟨a1, a2⟩ := sqrt125
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : 4 * Real.pi * 1e-7 * 1e6 * 0.5 ^ 2 / 2 * (2 / (1.25 * Real.sqrt 1.25))
      = 0.1 * Real.pi / (1.25 * Real.sqrt 1.25) := by
    have : (0 : ℝ) < Real.sqrt 1.25 := by positivity
    first | (field_simp; ring) | field_simp | ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem log10_bounds : (2.3024 : ℝ) < Real.log 10 ∧ Real.log 10 < 2.3027 := by
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have hr : (0 : ℝ) < 1000 / 1024 := by norm_num
  have u := Real.log_le_sub_one_of_pos hr
  have l := Real.one_sub_inv_le_log_of_pos hr
  have u' : Real.log (1000 / 1024) ≤ -0.0234375 := by
    have : (1000 : ℝ) / 1024 - 1 = -0.0234375 := by norm_num
    linarith
  have l' : (-0.024 : ℝ) ≤ Real.log (1000 / 1024) := by
    have : (1 : ℝ) - (1000 / 1024)⁻¹ = -0.024 := by norm_num
    linarith
  have h3 : 3 * Real.log 10 = 10 * Real.log 2 + Real.log (1000 / 1024) := by
    calc 3 * Real.log 10 = Real.log ((10 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
      _ = Real.log ((2 : ℝ) ^ 10 * (1000 / 1024)) := by norm_num
      _ = 10 * Real.log 2 + Real.log (1000 / 1024) := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  generalize Real.log (1000 / 1024) = L at h3 u' l'
  generalize Real.log 2 = a at h3 h2a h2b
  constructor <;> linarith

/-- Plug potential in kV for T_e = 1 keV and n_p/n_c = 10. -/
theorem plug_potential : (2.302 : ℝ) < 1 * Real.log 10 ∧ 1 * Real.log 10 < 2.303 := by
  obtain ⟨a, b⟩ := log10_bounds
  constructor <;> linarith

theorem dipole_ratio_L4 :
    Real.sqrt (1 + 3 * (3 / 4)) / (1 / 4) ^ 3 = 32 * Real.sqrt 13 ∧
    (115.37 : ℝ) < 32 * Real.sqrt 13 ∧ 32 * Real.sqrt 13 < 115.38 := by
  refine ⟨?_, ?_, ?_⟩
  · have e : (1 : ℝ) + 3 * (3 / 4) = 13 / 4 := by norm_num
    rw [e, Real.sqrt_div' 13 (by norm_num : (0 : ℝ) ≤ 4)]
    have : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]; ring
  · have : (3.6054 : ℝ) ≤ Real.sqrt 13 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  · have : Real.sqrt 13 ≤ (3.6056 : ℝ) := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith

theorem gyroradius_sq :
    (2.08e-4 : ℝ) < 2 * 1.6726e-27 * 1.602176634e-15 / (1.602176634e-19 * 1) ^ 2 ∧
    2 * 1.6726e-27 * 1.602176634e-15 / (1.602176634e-19 * 1) ^ 2 < (2.10e-4 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.MagneticMirror
