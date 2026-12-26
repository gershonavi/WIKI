import WikiPhysics.Basic

/-!
# The last-scattering surface (משטח הפיזור האחרון)

* **Measured inputs (published bars).** Planck 2018 (TT,TE,EE+lowE+lensing):
  `z* = 1089.92 ± 0.25`, `100 θ* = 1.04110 ± 0.00031`, `r* = 144.43 ± 0.26 Mpc`;
  Fixsen (2009): `T₀ = 2.72548 ± 0.00057 K`. These Planck numbers are themselves fits of the
  ΛCDM model to the CMB spectra, so the theorems below propagate them; they are **not an
  independent test**.
* **Propagated values.** `T* = T₀ (1 + z*) ∈ (2970, 2977) K`; the comoving distance
  `D_M = r*/θ* ∈ (13840, 13905) Mpc`; `θ*` in degrees `∈ (0.5963, 0.5967)`;
  the acoustic multipole `ℓ_A = π/θ* ∈ (301.6, 301.9)`.
* **Thickness (our model inputs).** With `H₀ = 67.36`, `Ω_m = 0.3153`, `Ω_r = 9.15 × 10⁻⁵`
  (definitions, Λ neglected at z*), `H(z*) > 1.5 × 10⁶ km/s/Mpc`, so a thickness `Δz = 80`
  is less than 16 Mpc comoving, less than 12% of `r*` (`thickness_small`). The value `Δz ≈ 80`
  is approximate.
* **Exact algebra.** For a power-law optical depth `τ ∝ zⁿ`, the visibility peak (`τ'' = τ'²`)
  is at `τ = (n − 1)/n` (`visibility_peak`); the toy numbers `n = 14.25` give `τ* ≈ 0.930` and
  `σ_z = z_peak/√(n(n−1)) ≈ 77.6`. The photon–baryon sound speed
  `c_s² = (c²/3)·4ρ_γ/(4ρ_γ + 3ρ_b) = c²/(3(1 + R))`.
* **Not checked.** The recombination history, the visibility function itself, the integrals for
  `r_s` and `D_M`, and the Eisenstein–Hu formula for `r_s` are not formalised.
-/

namespace WikiPhysics.LastScatteringSurface
open WikiPhysics

noncomputable section

/-! ## Measured inputs -/

axiom zStar : ℝ
/-- Planck 2018: z* = 1089.92 ± 0.25. -/
axiom zStar_bar : (pm 1089.92 0.25).mem zStar

axiom theta100 : ℝ
/-- Planck 2018: 100 θ* = 1.04110 ± 0.00031. -/
axiom theta100_bar : (pm 1.04110 0.00031).mem theta100

axiom rStar : ℝ
/-- Planck 2018: r* = 144.43 ± 0.26 Mpc. -/
axiom rStar_bar : (pm 144.43 0.26).mem rStar

axiom T0 : ℝ
/-- Fixsen 2009: T₀ = 2.72548 ± 0.00057 K. -/
axiom T0_bar : (pm 2.72548 0.00057).mem T0

/-! ## Propagated values -/

theorem temperature_at_last_scattering : 2970 < T0 * (1 + zStar) ∧ T0 * (1 + zStar) < 2977 := by
  have a1 : 2.72548 - 0.00057 ≤ T0 := T0_bar.1
  have a2 : T0 ≤ 2.72548 + 0.00057 := T0_bar.2
  have b1 : 1089.92 - 0.25 ≤ zStar := zStar_bar.1
  have b2 : zStar ≤ 1089.92 + 0.25 := zStar_bar.2
  constructor <;> nlinarith

/-- θ* in radians. -/
def thetaStar : ℝ := theta100 / 100

theorem thetaStar_bounds : 0.0104079 ≤ thetaStar ∧ thetaStar ≤ 0.0104141 := by
  have a1 : 1.04110 - 0.00031 ≤ theta100 := theta100_bar.1
  have a2 : theta100 ≤ 1.04110 + 0.00031 := theta100_bar.2
  unfold thetaStar
  constructor <;> linarith

theorem comoving_distance : 13840 < rStar / thetaStar ∧ rStar / thetaStar < 13905 := by
  obtain ⟨t1, t2⟩ := thetaStar_bounds
  have r1 : 144.43 - 0.26 ≤ rStar := rStar_bar.1
  have r2 : rStar ≤ 144.43 + 0.26 := rStar_bar.2
  have ht : 0 < thetaStar := by linarith
  constructor
  · rw [lt_div_iff₀ ht]; nlinarith
  · rw [div_lt_iff₀ ht]; nlinarith

theorem theta_degrees : 0.5963 < thetaStar * 180 / Real.pi ∧ thetaStar * 180 / Real.pi < 0.5967 := by
  obtain ⟨t1, t2⟩ := thetaStar_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem acoustic_multipole : 301.6 < Real.pi / thetaStar ∧ Real.pi / thetaStar < 301.9 := by
  obtain ⟨t1, t2⟩ := thetaStar_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have ht : 0 < thetaStar := by linarith
  constructor
  · rw [lt_div_iff₀ ht]; nlinarith
  · rw [div_lt_iff₀ ht]; nlinarith

/-! ## Thickness of the surface -/

/-- H(z*) in km/s/Mpc for H₀ = 67.36, Ω_m = 0.3153, Ω_r = 9.15e-5 (Λ neglected). -/
def Hstar : ℝ := 67.36 * Real.sqrt (0.3153 * 1090.92 ^ 3 + 9.15e-5 * 1090.92 ^ 4)

theorem Hstar_lower : 1.5e6 < Hstar := by
  unfold Hstar
  have h1 : Real.sqrt (23000 ^ 2) < Real.sqrt (0.3153 * 1090.92 ^ 3 + 9.15e-5 * 1090.92 ^ 4) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at h1
  nlinarith

/-- Comoving thickness for Δz = 80: c Δz / H(z*), with c = 299 792.458 km/s. -/
theorem thickness_small : 80 * 299792.458 / Hstar < 16 ∧ 80 * 299792.458 / Hstar < 0.12 * rStar := by
  have hH := Hstar_lower
  have hp : 0 < Hstar := by linarith
  have r1 : 144.43 - 0.26 ≤ rStar := rStar_bar.1
  have key : 80 * 299792.458 / Hstar < 16 := by
    rw [div_lt_iff₀ hp]; nlinarith
  exact ⟨key, by linarith⟩

/-! ## Visibility function of a power-law optical depth -/

/-- If τ' = nτ/z and τ'' = n(n−1)τ/z² (τ ∝ zⁿ), the peak condition τ'' = τ'² gives τ = (n−1)/n. -/
theorem visibility_peak (n τ z : ℝ) (hn : 0 < n) (hτ : 0 < τ) (hz : 0 < z)
    (hpeak : n * (n - 1) * τ / z ^ 2 = (n * τ / z) ^ 2) : τ = (n - 1) / n := by
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz.ne'
  rw [div_pow] at hpeak
  have h' : n * (n - 1) * τ = (n * τ) ^ 2 := (div_left_inj' hz2).mp hpeak
  have hprod : n * τ * (n - 1 - n * τ) = 0 := by linear_combination h'
  rcases mul_eq_zero.mp hprod with h0 | h0
  · exact absurd h0 (mul_pos hn hτ).ne'
  · rw [eq_div_iff hn.ne']; linarith

theorem toy_tau_peak : (0.9298 : ℝ) < (14.25 - 1) / 14.25 ∧ (14.25 - 1 : ℝ) / 14.25 < 0.9299 := by
  constructor <;> norm_num

theorem toy_width : 77.5 < 1066.8 / Real.sqrt (14.25 * 13.25) ∧ 1066.8 / Real.sqrt (14.25 * 13.25) < 77.7 := by
  have s1 : Real.sqrt (13.74 ^ 2) < Real.sqrt (14.25 * 13.25) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s2 : Real.sqrt (14.25 * 13.25) < Real.sqrt (13.75 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at s1
  rw [Real.sqrt_sq (by norm_num)] at s2
  have hs : 0 < Real.sqrt (14.25 * 13.25) := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-! ## Sound speed of the photon–baryon fluid -/

theorem sound_speed (cc rg rb : ℝ) (hg : 0 < rg) (hb : 0 ≤ rb) :
    cc ^ 2 / 3 * (4 * rg / (4 * rg + 3 * rb)) = cc ^ 2 / (3 * (1 + 3 * rb / (4 * rg))) := by
  have h1 : 4 * rg + 3 * rb ≠ 0 := (by linarith : (0 : ℝ) < 4 * rg + 3 * rb).ne'
  have h2 : rg ≠ 0 := hg.ne'
  have h4 : 0 ≤ 3 * rb / (4 * rg) := div_nonneg (by linarith) (by linarith)
  have h3 : 1 + 3 * rb / (4 * rg) ≠ 0 := (by linarith : (0 : ℝ) < 1 + 3 * rb / (4 * rg)).ne'
  first | (field_simp; ring) | field_simp

end

end WikiPhysics.LastScatteringSurface
