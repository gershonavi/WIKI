import WikiPhysics.Basic

/-!
# Fowler–Nordheim equation (משוואת פאולר–נורדהיים)

**No experimental axiom**: field-emission currents depend strongly on the
unknown local field enhancement at the emitter, so a measured current with an
error bar is not something this formula predicts on its own.

Checks:
* `wkb_exponent`: `(2/ħ)·√(2m)·(2/3)W^{3/2}/(eF) = (4√(2m)/(3ħeF))W^{3/2}`;
* `b_identity`: `8π/(3eh) = 4/(3eħ)` with `h = 2πħ`;
* `supply_integral`: `∫₀^∞ ε e^{−ε/d} dε = d²` in antiderivative form: the
  derivative of `−d(ε + d)e^{−ε/d}` is `ε e^{−ε/d}` (computed), and its value at 0
  is `−d²`;
* `prefactor`: `e m d²/(2π²ħ³)` with `d² = e²ħ²F²/(8mφ)` equals `e³F²/(16π²ħφ)`;
* `constants`: `a = e³/(8πh)` (in A eV V⁻², i.e. divided by e) lies between
  1.5414e-6 and 1.5415e-6, from the exact SI `e`, `h` and π bounds;
* `tungsten_exponent`: `6.8309 · 4.5^{3/2}/5` between 13.04 and 13.05
  (with `√4.5 ∈ (2.1213, 2.1214)`).
-/

namespace WikiPhysics.FowlerNordheim

open WikiPhysics

theorem wkb_exponent (hb s2m W eF : ℝ) (hhb : hb ≠ 0) (he : eF ≠ 0) :
    2 / hb * (s2m * (2 / 3 * W / eF)) = 4 * s2m / (3 * hb * eF) * W := by
  field_simp; ring

theorem b_identity (hb el : ℝ) (hhb : hb ≠ 0) (he : el ≠ 0) :
    8 * Real.pi / (3 * el * (2 * Real.pi * hb)) = 4 / (3 * el * hb) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

theorem supply_integral (d ε : ℝ) (hd : d ≠ 0) :
    HasDerivAt (fun ε => -(d * (ε + d) * Real.exp (-ε / d))) (ε * Real.exp (-ε / d)) ε ∧
    -(d * (0 + d) * Real.exp (-0 / d)) = -(d ^ 2) := by
  constructor
  · have h1 : HasDerivAt (fun ε : ℝ => -ε / d) (-1 / d) ε := by
      simpa using ((hasDerivAt_id ε).neg).div_const d
    have h2 : HasDerivAt (fun ε : ℝ => d * (ε + d)) d ε := by
      simpa using ((hasDerivAt_id ε).add_const d).const_mul d
    have h3 := (h2.mul h1.exp).neg
    convert h3 using 1
    field_simp; ring
  · simp; ring

theorem prefactor (el m d2 F hb φ : ℝ) (hm : m ≠ 0) (hhb : hb ≠ 0) (hφ : φ ≠ 0)
    (hd : d2 = el ^ 2 * hb ^ 2 * F ^ 2 / (8 * m * φ)) :
    el * m * d2 / (2 * Real.pi ^ 2 * hb ^ 3) = el ^ 3 * F ^ 2 / (16 * Real.pi ^ 2 * hb * φ) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hd]; field_simp; ring

theorem constants :
    1.5414e-6 < e ^ 3 / (8 * Real.pi * h) / e ∧ e ^ 3 / (8 * Real.pi * h) / e < 1.5415e-6 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : 0 < Real.pi := Real.pi_pos
  have he : (0:ℝ) < e := by unfold e; norm_num
  have hh : (0:ℝ) < h := by unfold h; norm_num
  have eq : e ^ 3 / (8 * Real.pi * h) / e = e ^ 2 / (8 * Real.pi * h) := by
    first | (field_simp; ring) | field_simp
  rw [eq]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; unfold e h; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; unfold e h; nlinarith

theorem tungsten_exponent (s : ℝ) (h1 : 2.1213 < s) (h2 : s < 2.1214) :
    13.04 < 6.8309 * (4.5 * s) / 5 ∧ 6.8309 * (4.5 * s) / 5 < 13.05 := by
  constructor <;> nlinarith

end WikiPhysics.FowlerNordheim
