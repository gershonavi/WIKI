import WikiPhysics.Basic

/-!
# Cosmic microwave background — קרינת הרקע הקוסמית

* `blackbody_stays_blackbody`: redshifting frequency and temperature by the same factor leaves hν/(k_B T) unchanged.
* `photon_density`, `kT_over_hc`: about 411 photons per cm³ for T = 2.72548 K, given a bound on ζ(3) as hypothesis.
* `last_scattering_temperature`: 2970 K < T₀(1 + z*) < 2977 K.
* `sachs_wolfe`, `peak_heights`: 1 − 2/3 = 1/3 and the odd and even peaks of the oscillator with baryons.
* `half_ionized`: X = 1/2 solves X²/(1 − X) = 1/2 and is the only solution in [0, 1).
* `angle_of_horizon`: the ratio 144.43/13870 lies inside the published bar of θ*.
  The distance 13870 Mpc is computed (outside Lean) from the same Planck fit, so this is a consistency check.

**Experimental axioms (all with published bars):**
* T₀ = 2.72548 ± 0.00057 K (Fixsen 2009); dipole amplitude 3362.08 ± 0.99 μK (Planck 2018 I); z* = 1089.92 ± 0.25 and
  100θ* = 1.04110 ± 0.00031 (Planck 2018 VI).
* velocity from Doppler boosting of the spots, 384 ± 78 (stat) ± 115 (syst) km/s (Planck 2013 XXVII). The bar 139 is our quadrature sum of the two.
  `velocity_within_error_bar`: the velocity from the dipole lies inside it, for every value of T₀ and of the amplitude inside their bars.
* T(z = 6.34) between 16.4 and 30.2 K (1σ range, Nature 2022): `past_temperature_within_error_bar`.
* the antenna temperature of 1965, 3.5 ± 1.0 K: `discovery_within_error_bar`.

**Not checked:** the Saha equation, the Friedmann integral for the age, and the cosmological parameters themselves.
-/

namespace WikiPhysics.CosmicMicrowaveBackground

noncomputable section

axiom T0 : ℝ
axiom T0_bar : (pm 2.72548 0.00057).mem T0
/-- dipole amplitude in kelvin -/
axiom dip : ℝ
axiom dip_bar : (pm 0.00336208 0.00000099).mem dip
axiom zStar : ℝ
axiom zStar_bar : (pm 1089.92 0.25).mem zStar
axiom theta100 : ℝ
axiom theta100_bar : (pm 1.04110 0.00031).mem theta100
/-- km/s, from aberration and modulation of the anisotropies; 139 is the quadrature sum of 78 and 115 -/
axiom vBoost : ℝ
axiom vBoost_bar : (pm 384 139).mem vBoost
axiom T634 : ℝ
axiom T634_bar : (16.4 : ℝ) ≤ T634 ∧ T634 ≤ 30.2
axiom T1965 : ℝ
axiom T1965_bar : (pm 3.5 1).mem T1965

theorem T0_bounds : (2.72491 : ℝ) ≤ T0 ∧ T0 ≤ 2.72605 := by
  obtain ⟨h1, h2⟩ := T0_bar
  dsimp only [pm] at h1 h2
  constructor <;> linarith

theorem dip_bounds : (0.00336109 : ℝ) ≤ dip ∧ dip ≤ 0.00336307 := by
  obtain ⟨h1, h2⟩ := dip_bar
  dsimp only [pm] at h1 h2
  constructor <;> linarith

theorem blackbody_stays_blackbody (nu T s : ℝ) (hs : s ≠ 0) (hT : T ≠ 0) :
    WikiPhysics.h * (nu / s) / (kB * (T / s)) = WikiPhysics.h * nu / (kB * T) := by
  have hk : kB ≠ 0 := by unfold kB; norm_num
  first | (field_simp; done) | (field_simp; ring1)

/-- speed of light in km/s times ΔT/T -/
theorem velocity_bounds : (369.5 : ℝ) < 299792.458 * dip / T0 ∧ 299792.458 * dip / T0 < (370.1 : ℝ) := by
  obtain ⟨a1, a2⟩ := T0_bounds
  obtain ⟨b1, b2⟩ := dip_bounds
  have h0 : 0 < T0 := by linarith
  constructor
  · rw [lt_div_iff₀ h0]; linarith
  · rw [div_lt_iff₀ h0]; linarith

theorem velocity_within_error_bar : (pm 384 139).mem (299792.458 * dip / T0) := by
  obtain ⟨a, b⟩ := velocity_bounds
  constructor
  · show (384 : ℝ) - 139 ≤ _; linarith
  · show _ ≤ (384 : ℝ) + 139; linarith

theorem quadrature_bar : (138.9 : ℝ) ^ 2 < 78 ^ 2 + 115 ^ 2 ∧ (78 : ℝ) ^ 2 + 115 ^ 2 < 139 ^ 2 := by norm_num

theorem past_temperature_within_error_bar : (16.4 : ℝ) ≤ T0 * (1 + 6.34) ∧ T0 * (1 + 6.34) ≤ 30.2 := by
  obtain ⟨a1, a2⟩ := T0_bounds
  constructor <;> linarith

theorem static_universe_excluded : ¬ ((16.4 : ℝ) ≤ T0) := by
  obtain ⟨a1, a2⟩ := T0_bounds
  intro h; linarith

theorem discovery_within_error_bar : (pm 3.5 1).mem T0 := by
  obtain ⟨a1, a2⟩ := T0_bounds
  constructor
  · show (3.5 : ℝ) - 1 ≤ _; linarith
  · show _ ≤ (3.5 : ℝ) + 1; linarith

theorem last_scattering_temperature : (2970 : ℝ) < T0 * (1 + zStar) ∧ T0 * (1 + zStar) < 2977 := by
  obtain ⟨a1, a2⟩ := T0_bounds
  obtain ⟨h1, h2⟩ := zStar_bar
  dsimp only [pm] at h1 h2
  constructor <;> nlinarith

theorem kT_over_hc : (189.42 : ℝ) < kB * 2.72548 / (WikiPhysics.h * c) ∧ kB * 2.72548 / (WikiPhysics.h * c) < (189.44 : ℝ) := by
  unfold kB WikiPhysics.h c
  constructor <;> norm_num

/-- 16 π ζ(3) (kT/hc)³ per cubic metre, with kT/hc and ζ(3) inside narrow bounds -/
theorem photon_density (z x : ℝ) (hz1 : 1.202 < z) (hz2 : z < 1.2021) (hx1 : 189.42 < x) (hx2 : x < 189.44) :
    (4.10e8 : ℝ) < 16 * Real.pi * z * x ^ 3 ∧ 16 * Real.pi * z * x ^ 3 < 4.12e8 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have c1 : (189.42 : ℝ) ^ 3 < x ^ 3 := by gcongr
  have c2 : x ^ 3 < (189.44 : ℝ) ^ 3 := by gcongr
  have q1 : (3.1415 : ℝ) * 1.202 < Real.pi * z := by nlinarith
  have q2 : Real.pi * z < (3.1416 : ℝ) * 1.2021 := by nlinarith
  have x0 : 0 < x ^ 3 := by positivity
  have e : 16 * Real.pi * z * x ^ 3 = 16 * ((Real.pi * z) * x ^ 3) := by ring
  rw [e]
  constructor
  · have : (3.1415 : ℝ) * 1.202 * 189.42 ^ 3 < (Real.pi * z) * x ^ 3 := by
      calc (3.1415 : ℝ) * 1.202 * 189.42 ^ 3 < 3.1415 * 1.202 * x ^ 3 := by
            apply mul_lt_mul_of_pos_left c1; norm_num
        _ < (Real.pi * z) * x ^ 3 := mul_lt_mul_of_pos_right q1 x0
    norm_num at this ⊢
    linarith
  · have : (Real.pi * z) * x ^ 3 < (3.1416 : ℝ) * 1.2021 * 189.44 ^ 3 := by
      calc (Real.pi * z) * x ^ 3 < 3.1416 * 1.2021 * x ^ 3 := mul_lt_mul_of_pos_right q2 x0
        _ < (3.1416 : ℝ) * 1.2021 * 189.44 ^ 3 := by
            apply mul_lt_mul_of_pos_left c2; norm_num
    norm_num at this ⊢
    linarith

theorem sachs_wolfe (P : ℝ) : P - 2 / 3 * P = P / 3 := by ring

/-- Θ + Φ = Φ/3 (1 + 3R) C − R Φ at C = −1, +1 and at the start R-independent -/
theorem peak_heights (P R : ℝ) :
    P / 3 * (1 + 3 * R) * (-1) - R * P = -(P / 3 * (1 + 6 * R)) ∧ P / 3 * (1 + 3 * R) * 1 - R * P = P / 3 := by
  constructor <;> ring

theorem half_ionized (X : ℝ) (h0 : 0 ≤ X) (h1 : X < 1) : X ^ 2 / (1 - X) = 1 / 2 ↔ X = 1 / 2 := by
  have hp : 0 < 1 - X := by linarith
  rw [div_eq_iff hp.ne']
  constructor
  · intro h
    have h2 : (X - 1 / 2) * (X + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3 <;> linarith
  · intro h; subst h; norm_num

theorem angle_of_horizon : (pm 1.04110 0.00031).mem (100 * (144.43 / 13870)) := by
  constructor
  · show (1.04110 : ℝ) - 0.00031 ≤ _; norm_num
  · show _ ≤ (1.04110 : ℝ) + 0.00031; norm_num

theorem peak_spacing : (309 : ℝ) < (2075 - 220.6) / 6 ∧ ((2075 : ℝ) - 220.6) / 6 < 309.1 := by constructor <;> norm_num

theorem dark_share : (0.842 : ℝ) < 0.1200 / (0.1200 + 0.02237) ∧ (0.1200 : ℝ) / (0.1200 + 0.02237) < 0.844 := by
  constructor <;> norm_num

end

end WikiPhysics.CosmicMicrowaveBackground
