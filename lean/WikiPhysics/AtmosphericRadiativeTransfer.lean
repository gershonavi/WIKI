import WikiPhysics.Basic

/-!
# Atmospheric radiative transfer codes — the simplest forward model

* Experimental axiom: global-mean outgoing longwave radiation (OLR) at the top of the
  atmosphere, 240 ± 2 W/m² (CERES-era value; the bar is ours, of the size of the
  satellite calibration uncertainty).
* Theory: Stefan–Boltzmann with the exact SI value σ = 5.670374419 × 10⁻⁸ W m⁻² K⁻⁴.
  - `effective_temperature`: any T with σT⁴ inside the bar lies in [254.4, 255.6] K.
  - one grey, isothermal layer at the radiative-equilibrium temperature over a black surface
    at Ts = 288 K gives OLR = (1 − ε/2) σ Ts⁴.
    `grey_layer_within`: with ε = 0.77 the model lies in the bar. ε is *fitted*, so this only
    shows the model can be made consistent — a weak check.
  - `no_atmosphere_excluded` (ε = 0, OLR = σ Ts⁴ ≈ 390 W/m²) and `black_layer_excluded`
    (ε = 1, ≈ 195 W/m²) are outside the bar.
-/

namespace WikiPhysics.AtmosphericRadiativeTransfer

noncomputable def sigma : ℝ := 5.670374419e-8

def olrBar : Bar := ⟨240 - 2, 240 + 2⟩
axiom olr : ℝ
axiom olr_measured : olrBar.mem olr

noncomputable def greyOLR (ε Ts : ℝ) : ℝ := (1 - ε / 2) * sigma * Ts ^ 4

theorem effective_temperature (T : ℝ) (hT : 0 ≤ T) (h : olrBar.mem (sigma * T ^ 4)) :
    254.4 ≤ T ∧ T ≤ 255.6 := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (240 - 2 : ℝ) ≤ sigma * T ^ 4 := h1
  have h2' : sigma * T ^ 4 ≤ 240 + 2 := h2
  unfold sigma at h1' h2'
  constructor
  · by_contra hc
    push_neg at hc
    have : T ^ 4 < (254.4 : ℝ) ^ 4 := pow_lt_pow_left₀ hc hT (by norm_num)
    nlinarith
  · by_contra hc
    push_neg at hc
    have : (255.6 : ℝ) ^ 4 < T ^ 4 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    nlinarith

theorem grey_layer_within : olrBar.mem (greyOLR 0.77 288) := by
  unfold greyOLR sigma olrBar; constructor <;> norm_num

theorem no_atmosphere_excluded : ¬ olrBar.mem (greyOLR 0 288) := by
  unfold greyOLR sigma olrBar; rintro ⟨-, h⟩; norm_num at h

theorem black_layer_excluded : ¬ olrBar.mem (greyOLR 1 288) := by
  unfold greyOLR sigma olrBar; rintro ⟨h, -⟩; norm_num at h

end WikiPhysics.AtmosphericRadiativeTransfer
