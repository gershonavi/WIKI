import WikiPhysics.Basic

/-!
# Edwin Hall — the Hall voltage and the universality of h/e²

* Experimental axiom: relative difference between the ν = 2 quantum Hall resistance of epitaxial graphene
  and of GaAs, (−4.7 ± 8.7) × 10⁻¹¹ (Janssen et al., Metrologia 49, 294 (2012)).
* Theory: R_xy = h/(νe²) exactly, independent of the material: difference 0 — inside.
* Excluded: a material-dependent correction of 3 × 10⁻¹⁰ (or larger).
* Worked identities: V_H = IB/(nqt) from qE = qvB, the copper strip, the gold leaf, the semiconductor sensor,
  R_xy = B/(n_s e) = h/(νe²) at filling ν, the plateau values.
-/

namespace WikiPhysics.EdwinHall

axiom delta : ℝ
axiom delta_measured : (pm (-4.7e-11) 8.7e-11).mem delta

theorem universality_within_error_bar : (pm (-4.7e-11) 8.7e-11).mem 0 := by
  constructor <;> norm_num

theorem correction_excluded : ¬ (pm (-4.7e-11) 8.7e-11).mem 3e-10 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Force balance qE = qvB with I = n q v w t gives V_H = E w = I B/(n q t). -/
theorem hall_voltage (I B n q w t : ℝ) (hn : n ≠ 0) (hq : q ≠ 0) (hw : w ≠ 0) (ht : t ≠ 0) :
    (I / (n * q * w * t)) * B * w = I * B / (n * q * t) := by
  field_simp

theorem copper : (7.35e-6 : ℝ) < 10 * 1 / (8.49e28 * 1.602176634e-19 * 1e-4) ∧
    (10 * 1 / (8.49e28 * 1.602176634e-19 * 1e-4) : ℝ) < 7.36e-6 := by
  constructor <;> norm_num

theorem gold_leaf : (1.05e-4 : ℝ) < 0.1 * 1 / (5.9e28 * 1.602176634e-19 * 1e-7) ∧
    (0.1 * 1 / (5.9e28 * 1.602176634e-19 * 1e-7) : ℝ) < 1.06e-4 := by
  constructor <;> norm_num

theorem sensor : (3.1e-6 : ℝ) < 1e-3 * 5e-5 / (1e22 * 1.602176634e-19 * 1e-5) ∧
    (1e-3 * 5e-5 / (1e22 * 1.602176634e-19 * 1e-5) : ℝ) < 3.13e-6 := by
  constructor <;> norm_num

/-- At filling ν = n_s h/(eB) the classical B/(n_s e) equals h/(νe²). -/
theorem quantized (ns h e B : ℝ) (hn : ns ≠ 0) (hh : h ≠ 0) (he : e ≠ 0) (hB : B ≠ 0) :
    B / (ns * e) = h / ((ns * h / (e * B)) * e ^ 2) := by
  field_simp

theorem plateaus : 12906.4037 < h / e ^ 2 / 2 ∧ h / e ^ 2 / 2 < 12906.4038 ∧
    25812.8074 < h / e ^ 2 ∧ h / e ^ 2 < 25812.8075 := by
  unfold h e; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.EdwinHall
