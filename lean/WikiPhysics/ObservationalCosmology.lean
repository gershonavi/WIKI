import WikiPhysics.Basic

/-!
# Observational cosmology (קוסמולוגיה תצפיתית)

* Hubble time 1/H₀ = 977.79/67.4 ≈ 14.5 Gyr; a galaxy at z = 0.01 with H₀ = 70 is at ≈ 42.8 Mpc.
* Hubble tension: Planck 2018 H₀ = 67.4 ± 0.5, SH0ES 2022 H₀ = 73.04 ± 1.04 km/s/Mpc. The two bars do not
  overlap and the difference is > 4.8 σ; Hubble's 1929 value 500 is excluded by both.
* CMB: T₀ = 2.72548(57) K (FIRAS). Penzias–Wilson's 3.5 ± 1.0 K is consistent; Alpher–Herman's 5 K excluded.
  Wien peak 58.789 GHz/K × T₀ ≈ 160.2 GHz. Dipole ΔT = 3.36208(99) mK gives v = c ΔT/T₀ within 0.2 km/s of
  369.82 km/s. Last scattering at z = 1089.9: T ≈ 2973 K. Acoustic scale ℓ_A = π/θ* with
  100 θ* = 1.04110: ℓ_A ≈ 301.8.
* Neutrino background: entropy ratio (2 + 7/8·4)/2 = 11/4, so T_ν = (4/11)^{1/3} T₀ ∈ (1.945, 1.946) K;
  N_eff = 2.99 ± 0.17 (Planck): the standard 3.044 is inside, a fourth thermal neutrino (4) is excluded.
* Helium: Y = 2r/(1+r) with r = n/p. r = 0.14 gives Y = 0.2456, inside Y_p = 0.2453 ± 0.0034 (Aver et al.
  2021); the freeze-out ratio 1/6 without neutron decay (Y = 2/7) and r = 1 (Y = 1) are excluded.
* High redshift: Lyman-α at z = 10 lands at 1337 nm; surface brightness falls as (1+z)⁴ (16 at z = 1).
-/

namespace WikiPhysics.ObservationalCosmology

theorem hubble_time : (14.50 : ℝ) < 977.79 / 67.4 ∧ 977.79 / 67.4 < (14.51 : ℝ) := by norm_num

theorem nearby_galaxy : (42.8 : ℝ) < 299792.458 * 0.01 / 70 ∧ 299792.458 * 0.01 / 70 < (42.9 : ℝ) := by
  norm_num

axiom H0_planck : ℝ
axiom H0_planck_bar : (pm 67.4 0.5).mem H0_planck
axiom H0_shoes : ℝ
axiom H0_shoes_bar : (pm 73.04 1.04).mem H0_shoes

theorem no_common_H0 (x : ℝ) (h1 : (pm 67.4 0.5).mem x) (h2 : (pm 73.04 1.04).mem x) : False := by
  obtain ⟨_, a2⟩ := h1
  obtain ⟨b1, _⟩ := h2
  norm_num at a2 b1; linarith

theorem tension_sigma : 4.8 < (73.04 - 67.4) / Real.sqrt (1.04 ^ 2 + 0.5 ^ 2) := by
  have hs : Real.sqrt (1.04 ^ 2 + 0.5 ^ 2) < 1.155 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < Real.sqrt (1.04 ^ 2 + 0.5 ^ 2) := Real.sqrt_pos.2 (by norm_num)
  rw [lt_div_iff₀ hpos]; linarith

theorem hubble_1929_excluded : ¬ (pm 67.4 0.5).mem 500 ∧ ¬ (pm 73.04 1.04).mem 500 := by
  constructor <;> rintro ⟨h1, h2⟩ <;> norm_num at h1 h2

axiom T0 : ℝ
axiom T0_bar : (pm 2.72548 0.00057).mem T0

theorem penzias_wilson_consistent : (pm 3.5 1.0).mem 2.72548 := by
  constructor <;> norm_num

theorem alpher_herman_excluded : ¬ (pm 2.72548 0.00057).mem 5 := by
  rintro ⟨h1, h2⟩; norm_num at h1 h2

theorem wien_peak : (160.2 : ℝ) < 58.789 * 2.72548 ∧ 58.789 * 2.72548 < (160.3 : ℝ) := by norm_num

/-- Dipole: v = c ΔT / T₀ with ΔT in mK, so c is written in km/s per 1000. -/
theorem dipole_within_error_bar (T d : ℝ) (hT : (pm 2.72548 0.00057).mem T)
    (hd : (pm 3.36208 0.00099).mem d) : |299.792458 * d / T - 369.82| < 0.2 := by
  obtain ⟨t1, t2⟩ := hT
  obtain ⟨d1, d2⟩ := hd
  norm_num at t1 t2 d1 d2
  have hT0 : 0 < T := by linarith
  rw [abs_lt]; constructor
  · have : 369.62 < 299.792458 * d / T := by rw [lt_div_iff₀ hT0]; linarith
    linarith
  · have : 299.792458 * d / T < 370.02 := by rw [div_lt_iff₀ hT0]; linarith
    linarith

theorem last_scattering_temperature :
    (2970 : ℝ) < 2.72548 * (1 + 1089.9) ∧ 2.72548 * (1 + 1089.9) < (2976 : ℝ) := by norm_num

theorem acoustic_scale : 301 < Real.pi / 0.0104110 ∧ Real.pi / 0.0104110 < 302 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem entropy_ratio : ((2 : ℝ) + 7 / 8 * 4) / 2 = 11 / 4 := by norm_num

theorem neutrino_temperature (t : ℝ) (ht : 0 < t) (h : t ^ 3 = 4 / 11 * 2.72548 ^ 3) :
    1.945 < t ∧ t < 1.946 := by
  constructor
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ ht.le hn 3
    rw [h] at this; norm_num at this
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ (by norm_num) hn 3
    rw [h] at this; norm_num at this

axiom Neff : ℝ
axiom Neff_bar : (pm 2.99 0.17).mem Neff

theorem standard_Neff_within_error_bar : (pm 2.99 0.17).mem 3.044 := by
  constructor <;> norm_num

theorem fourth_neutrino_excluded : ¬ (pm 2.99 0.17).mem 4 := by
  rintro ⟨h1, h2⟩; norm_num at h1 h2

noncomputable def Y (r : ℝ) : ℝ := 2 * r / (1 + r)

axiom Yp : ℝ
axiom Yp_bar : (pm 0.2453 0.0034).mem Yp

theorem helium_within_error_bar : (pm 0.2453 0.0034).mem (Y 0.14) := by
  unfold Y; constructor <;> norm_num

theorem no_neutron_decay_excluded : ¬ (pm 0.2453 0.0034).mem (Y (1 / 6)) := by
  unfold Y; rintro ⟨h1, h2⟩; norm_num at h1 h2

theorem no_boltzmann_suppression_excluded : ¬ (pm 0.2453 0.0034).mem (Y 1) := by
  unfold Y; rintro ⟨h1, h2⟩; norm_num at h1 h2

theorem lyman_alpha_z10 : (121.567 : ℝ) * (1 + 10) = 1337.237 := by norm_num

theorem tolman_dimming : ((1 : ℝ) + 1) ^ 4 = 16 ∧ ((1 : ℝ) + 10) ^ 4 = 14641 := by norm_num

end WikiPhysics.ObservationalCosmology
