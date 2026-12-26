import WikiPhysics.Basic

/-!
# Reflection (החזרה (פיזיקה))

* **Measured value (axiom; the bar is ours).** An uncoated crown-glass surface reflects
  "about 4 %" of normally incident visible light. Axiom: reflectance in `[0.039, 0.045]`
  (**our** bar).
* **Theory vs experiment.** `fresnel_bk7_within_error_bar`: the normal-incidence Fresnel
  reflectance `((n − 1)/(n + 1))²` with the catalogue index `n_d = 1.5168` of N-BK7 lies in
  `(0.0421, 0.0422)`, inside the bar. `no_reflection_outside_error_bar`: index matching
  (`n = 1`, e.g. glass in an index-matching oil) predicts zero, outside the bar.
* **Exact algebra.**
  - `normal_incidence_r`: from the boundary conditions `E_i + E_r = E_t` and
    `n₁(E_i − E_r) = n₂ E_t`, `E_r/E_i = (n₁ − n₂)/(n₁ + n₂)`.
  - `energy_conservation`: `r² + (n₂/n₁) t² = 1` with `t = 2n₁/(n₁ + n₂)`.
  - `brewster`: if the refracted ray is perpendicular to the reflected one (`θ_t = π/2 − θ_i`)
    then Snell's law gives `n₁ sin θ_i = n₂ cos θ_i`, i.e. `tan θ_B = n₂/n₁`.
  - `fermat_equal_angles`: at the reflection point `x = t a`, `d − x = t b` the two sines
    `x/√(x² + a²)` and `(d − x)/√((d − x)² + b²)` are equal (equal angles).
  - `acoustic_rt`: `R + T = 1` for `R = ((Z₂ − Z₁)/(Z₂ + Z₁))²`, `T = 4Z₁Z₂/(Z₁ + Z₂)²`.
* **Numbers.** Reflectances 0.0204 (water), 0.04 (n = 1.5), 0.1724 (diamond), 0.36 (germanium);
  the MgF₂ quarter-wave coating `((1.52 − 1.38²)/(1.52 + 1.38²))² ∈ (0.0126, 0.0127)`; the air–water
  acoustic transmission `∈ (1.115, 1.116) × 10⁻³`; the lunar round trip `2 × 384400 km / c ∈ (2.564, 2.565) s`;
  the mirror equation example `s' = 60 cm`; the Fermat example path `√45 + √5 = √80`.
* **Not checked.** The oblique Fresnel formulas, the critical and Brewster angles in degrees
  (they need arctan/arcsin), the reflectance of silver and the neutron critical angle.
-/

namespace WikiPhysics.ReflectionPhysics
open WikiPhysics

noncomputable section

/-- Normal-incidence reflectance from medium of index 1 into index `n`. -/
def Rnorm (n : ℝ) : ℝ := ((n - 1) / (n + 1)) ^ 2

/-- Measured reflectance of an uncoated crown-glass surface. -/
axiom Rglass : ℝ
/-- "About 4 %": `[0.039, 0.045]` (our bar). -/
axiom Rglass_bar : (⟨0.039, 0.045⟩ : Bar).mem Rglass

theorem fresnel_bk7_within_error_bar : (⟨0.039, 0.045⟩ : Bar).mem (Rnorm 1.5168) := by
  unfold Rnorm Bar.mem; constructor <;> norm_num

theorem no_reflection_outside_error_bar : ¬ (⟨0.039, 0.045⟩ : Bar).mem (Rnorm 1) := by
  unfold Rnorm Bar.mem; norm_num

/-! ## Exact algebra -/

theorem normal_incidence_r (n1 n2 Ei Er Et : ℝ) (hn : 0 < n1 + n2) (hE : Ei ≠ 0)
    (h1 : Ei + Er = Et) (h2 : n1 * (Ei - Er) = n2 * Et) : Er / Ei = (n1 - n2) / (n1 + n2) := by
  have hn' : n1 + n2 ≠ 0 := hn.ne'
  rw [div_eq_div_iff hE hn']
  subst h1
  linarith

theorem energy_conservation (n1 n2 : ℝ) (h1 : 0 < n1) (h2 : 0 < n2) :
    ((n1 - n2) / (n1 + n2)) ^ 2 + n2 / n1 * (2 * n1 / (n1 + n2)) ^ 2 = 1 := by
  have : n1 + n2 ≠ 0 := by linarith
  have : n1 ≠ 0 := h1.ne'
  field_simp
  ring

theorem brewster (n1 n2 a : ℝ) (hsnell : n1 * Real.sin a = n2 * Real.sin (Real.pi / 2 - a)) :
    n1 * Real.sin a = n2 * Real.cos a := by
  rw [Real.sin_pi_div_two_sub] at hsnell
  exact hsnell

theorem fermat_equal_angles (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (t * a) / Real.sqrt ((t * a) ^ 2 + a ^ 2) = (t * b) / Real.sqrt ((t * b) ^ 2 + b ^ 2) := by
  have hs : ∀ u : ℝ, 0 < u → Real.sqrt ((t * u) ^ 2 + u ^ 2) = u * Real.sqrt (t ^ 2 + 1) := by
    intro u hu
    rw [show (t * u) ^ 2 + u ^ 2 = u ^ 2 * (t ^ 2 + 1) by ring,
      Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le]
  rw [hs a ha, hs b hb]
  have hq : 0 < Real.sqrt (t ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have : a ≠ 0 := ha.ne'
  have : b ≠ 0 := hb.ne'
  have : Real.sqrt (t ^ 2 + 1) ≠ 0 := hq.ne'
  field_simp

theorem acoustic_rt (Z1 Z2 : ℝ) (h1 : 0 < Z1) (h2 : 0 < Z2) :
    ((Z2 - Z1) / (Z2 + Z1)) ^ 2 + 4 * Z1 * Z2 / (Z1 + Z2) ^ 2 = 1 := by
  have : Z2 + Z1 ≠ 0 := by linarith
  have : Z1 + Z2 ≠ 0 := by linarith
  field_simp
  ring

/-! ## Numbers -/

theorem water_R : 0.0203 < Rnorm 1.333 ∧ Rnorm 1.333 < 0.0205 := by
  unfold Rnorm; constructor <;> norm_num

theorem glass_R : Rnorm 1.5 = 0.04 := by unfold Rnorm; norm_num

theorem diamond_R : 0.1723 < Rnorm 2.42 ∧ Rnorm 2.42 < 0.1725 := by
  unfold Rnorm; constructor <;> norm_num

theorem germanium_R : Rnorm 4 = 0.36 := by unfold Rnorm; norm_num

theorem quarter_wave :
    0.0126 < ((1.52 - (1.38 : ℝ) ^ 2) / (1.52 + 1.38 ^ 2)) ^ 2 ∧
      ((1.52 - (1.38 : ℝ) ^ 2) / (1.52 + 1.38 ^ 2)) ^ 2 < 0.0127 := by
  constructor <;> norm_num

theorem air_water_transmission :
    1.115e-3 < 4 * (1.204 * 343 : ℝ) * 1.48e6 / (1.204 * 343 + 1.48e6) ^ 2 ∧
      4 * (1.204 * 343 : ℝ) * 1.48e6 / (1.204 * 343 + 1.48e6) ^ 2 < 1.116e-3 := by
  constructor <;> norm_num

theorem lunar_round_trip : 2.564 < 2 * 384400e3 / c ∧ 2 * 384400e3 / c < 2.565 := by
  unfold c; constructor <;> norm_num

theorem mirror_equation : (1 : ℝ) / (2 / 40 - 1 / 30) = 60 := by norm_num

theorem fermat_example : Real.sqrt 45 + Real.sqrt 5 = Real.sqrt 80 := by
  have h45 : Real.sqrt 45 = 3 * Real.sqrt 5 := by
    rw [show (45 : ℝ) = 3 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h80 : Real.sqrt 80 = 4 * Real.sqrt 5 := by
    rw [show (80 : ℝ) = 4 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h45, h80]; ring

end

end WikiPhysics.ReflectionPhysics
