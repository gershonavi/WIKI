import WikiPhysics.Basic

/-!
# Photocatalysis (פוטוקטליזה)

* `threshold`: `hc/E_g` for 3.2 eV is between 387 and 388 nm; `water_photon`: 1.23 eV corresponds to 1008 nm;
* `per_electron`: 237.1 kJ per mole of H₂ is 1.23 eV per electron (two electrons, exact SI constants);
* `langmuir`: the balance of adsorption and desorption gives `Θ = KC/(1 + KC)`; `rates`: the worked example;
* `yield_lt_one`: `k_s/(k_s + k_r) < 1`.

Experiment (axiom): `sth`, solar-to-hydrogen efficiency 0.76 % (Nishiyama et al., Nature 598, 304, 2021, maximum value).
The paper's abstract gives no error; the bar ± 0.01 is **ours**. `sth_below_ceiling`: it lies below the photon-budget ceiling, and
above half of it. The ceiling uses a UV share of 3.5 % and a mean photon of 3.4 eV, rounded estimates of ours.

Not checked: band positions, the reaction steps, the figure's black-body curve.
-/

namespace WikiPhysics.Photocatalysis

noncomputable section

def lamNm (E : ℝ) : ℝ := WikiPhysics.h * WikiPhysics.c / (E * WikiPhysics.e) * 1e9

theorem threshold : (387 : ℝ) < lamNm 3.2 ∧ lamNm 3.2 < (388 : ℝ) := by
  unfold lamNm WikiPhysics.h WikiPhysics.c WikiPhysics.e; constructor <;> norm_num

theorem water_photon : (1007 : ℝ) < lamNm 1.23 ∧ lamNm 1.23 < (1009 : ℝ) := by
  unfold lamNm WikiPhysics.h WikiPhysics.c WikiPhysics.e; constructor <;> norm_num

theorem per_electron : (1.228 : ℝ) < 237100 / (2 * (WikiPhysics.NA * WikiPhysics.e)) ∧
    237100 / (2 * (WikiPhysics.NA * WikiPhysics.e)) < (1.230 : ℝ) := by
  unfold WikiPhysics.NA WikiPhysics.e; constructor <;> norm_num

theorem langmuir (ka kd C T : ℝ) (hd : 0 < kd) (ha : 0 < ka) (hC : 0 < C) (h : ka * C * (1 - T) = kd * T) :
    T = ka / kd * C / (1 + ka / kd * C) := by
  have p : (0 : ℝ) < 1 + ka / kd * C := by positivity
  rw [eq_div_iff p.ne']
  field_simp
  linarith

theorem rates : (0.18 : ℝ) < 2 * 0.1 * 1 / (1 + 0.1 * 1) ∧ 2 * 0.1 * 1 / (1 + 0.1 * 1) < (0.183 : ℝ) ∧
    (1.81 : ℝ) < 2 * 0.1 * 100 / (1 + 0.1 * 100) ∧ 2 * 0.1 * 100 / (1 + 0.1 * 100) < (1.82 : ℝ) := by norm_num

theorem yield_lt_one (ks kr : ℝ) (hs : 0 < ks) (hr : 0 < kr) : ks / (ks + kr) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

theorem yield_example : (0.090 : ℝ) < 0.1 / (0.1 + 1) ∧ 0.1 / (0.1 + 1) < (0.091 : ℝ) := by norm_num

/-- per cent -/
axiom sth : ℝ
axiom sth_bar : (pm 0.76 0.01).mem sth

def ceiling : ℝ := 100 * (0.035 * 1.23 / 3.4)

theorem ceiling_value : (1.26 : ℝ) < ceiling ∧ ceiling < (1.27 : ℝ) := by
  unfold ceiling; norm_num

theorem sth_below_ceiling : sth < ceiling ∧ ceiling / 2 < sth := by
  have a : (0.76 : ℝ) - 0.01 ≤ sth := sth_bar.1
  have b : sth ≤ (0.76 : ℝ) + 0.01 := sth_bar.2
  obtain ⟨c, d⟩ := ceiling_value
  constructor <;> linarith

end

end WikiPhysics.Photocatalysis
