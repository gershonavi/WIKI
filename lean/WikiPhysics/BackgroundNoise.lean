import WikiPhysics.Basic

/-!
# Background noise — the cosmic microwave background as the "noise" Penzias and Wilson found

In 1965 Penzias and Wilson measured an antenna temperature at 4.08 GHz that they could not
remove: an excess of 3.5 ± 1.0 K from every direction.

* Experimental axiom: the excess antenna temperature, with the bar they quoted, 2.5–4.5 K.
* Theory: a black-body background at T₀ = 2.7255 K (the modern FIRAS value, taken as given).
  At 4.08 GHz the Rayleigh–Jeans brightness temperature is T₀ · x/(eˣ − 1) with
  x = hν/(k T₀) ≈ 0.0718; here we use the lower bound T₀ (1 − x/2) ≤ T_b ≤ T₀, which needs
  no exponential.
* `cmb_within`: every T_b between T₀ (1 − x/2) and T₀ lies inside the bar;
* `no_background_excluded`: zero excess (no background) is outside it;
* `five_kelvin_excluded`: the ≈ 5 K estimated by Alpher and Herman (1948) is outside it.
-/

namespace WikiPhysics.BackgroundNoise

def T0 : ℝ := 2.7255
def nu : ℝ := 4.08e9

noncomputable def x : ℝ := h * nu / (kB * T0)

def tBar : Bar := ⟨2.5, 4.5⟩
axiom tExcess : ℝ
axiom tExcess_measured : tBar.mem tExcess

theorem x_small : x < 0.072 := by
  unfold x h nu kB T0
  rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem cmb_within (Tb : ℝ) (h1 : T0 * (1 - x / 2) ≤ Tb) (h2 : Tb ≤ T0) : tBar.mem Tb := by
  have hx := x_small
  have hx0 : 0 < x := by unfold x h nu kB T0; positivity
  unfold tBar
  unfold T0 at h1 h2
  constructor <;> nlinarith

theorem no_background_excluded : ¬ tBar.mem 0 := by
  unfold tBar; rintro ⟨h, -⟩; norm_num at h

theorem five_kelvin_excluded : ¬ tBar.mem 5 := by
  unfold tBar; rintro ⟨-, h⟩; norm_num at h

end WikiPhysics.BackgroundNoise
