import WikiPhysics.Basic

/-!
# Charge exchange (חילוף מטען)

**Experimental axiom**: the wavelength (in air) of the C VI `n = 8 → 7` line used in
charge-exchange recombination spectroscopy of tokamak plasmas, about 529.05 nm; the bar
`[529.0, 529.1] nm` is *ours* (it covers the fine-structure components and the quoted values).
Theory: hydrogen-like carbon with reduced-mass Rydberg `Ry/(1 + mₑ/M)`, `Ry = 13.605693122990 eV`,
`mₑ/M = 1/21874.7`, `hc = 1239.84198 eV nm`, refractive index of air `1.000279`:
`λ_air = 529.09 nm`, inside the bar (`cvi_within_error_bar`); the vacuum value 529.23 nm is
outside (`cvi_vacuum_outside_error_bar`), so the air correction matters at this precision.

Exact checks of the classical over-the-barrier model:
* with `s = √q`, the top of the barrier `−1/x − q/(R − x)` is at `x = R/(1 + s)` with value
  `−(1 + s)²/R`;
* the barrier top equals the Stark-shifted level `−I − q/R` iff `R = (1 + 2s)/I`;
* for `O⁸⁺ + H` (`q = 8`, `I = 1/2` hartree): `13.31 < R_c < 13.32` a₀.
-/

namespace WikiPhysics.ChargeExchange

open WikiPhysics Real

theorem barrier_top (s R : ℝ) (hs : 0 < s) (hR : 0 < R) :
    -1 / (R / (1 + s)) - s ^ 2 / (R - R / (1 + s)) = -(1 + s) ^ 2 / R := by
  have h1 : (1 + s) ≠ 0 := by linarith
  have h2 : R - R / (1 + s) = R * s / (1 + s) := by field_simp; ring
  rw [h2]
  field_simp
  ring

theorem capture_radius (s R I : ℝ) (hR : 0 < R) (hI : 0 < I) :
    -(1 + s) ^ 2 / R = -I - s ^ 2 / R ↔ R = (1 + 2 * s) / I := by
  rw [eq_div_iff hI.ne']
  constructor
  · intro h; field_simp at h; nlinarith [h]
  · intro h; field_simp; nlinarith [h]

theorem oxygen_capture : (13.31:ℝ) < (2 * Real.sqrt 8 + 1) / 0.5 ∧ (2 * Real.sqrt 8 + 1) / 0.5 < 13.32 := by
  have h1 : (2.8284:ℝ) < Real.sqrt 8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 8 < (2.8285:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

noncomputable def E_cvi : ℝ := 13.605693122990 / (1 + 1 / 21874.7) * 36 * (1 / 49 - 1 / 64)
noncomputable def lam_vac : ℝ := 1239.84198 / E_cvi
noncomputable def lam_air : ℝ := lam_vac / 1.000279

axiom lam_measured : ℝ
def lam_bar : Bar := ⟨529.0, 529.1⟩
axiom lam_measured_bar : lam_bar.mem lam_measured

theorem cvi_within_error_bar : lam_bar.mem lam_air := by
  simp only [lam_bar, Bar.mem, lam_air, lam_vac, E_cvi]; constructor <;> norm_num

theorem cvi_vacuum_outside_error_bar : ¬ lam_bar.mem lam_vac := by
  simp only [lam_bar, Bar.mem, lam_vac, E_cvi]; norm_num

end WikiPhysics.ChargeExchange
