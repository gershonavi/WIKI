import WikiPhysics.Basic

/-!
# Diffraction limit (גבול העקיפה)

Exact statements:
* `slit`: pairing two halves of an aperture gives `sin θ = λ/D`;
* `abbe`: oblique illumination, zeroth order at `-α`, first at `+α`, gives `d = λ/(2 n sin α)`;
  `abbe_bound`: since `sin α ≤ 1`, no lens in air beats `λ/2`; `axial`: straight illumination is worse by a factor 2;
* `heisenberg`: `h / (2 (h/λ) s) = λ/(2 s)`;
* `gauss_product`: the product of waist and divergence does not depend on the waist;
* worked numbers.

No experimental axiom: all numbers are consequences of the geometry; no measured resolution with a published error was
looked up. The factor 1.22 (zero of a Bessel function) is inserted, not proved. The STED formula is taken from the
literature; only its worked number is checked.
-/

namespace WikiPhysics.DiffractionLimit

noncomputable section

open Real

theorem slit (D lam s : ℝ) (hD : D ≠ 0) (h : D / 2 * s = lam / 2) : s = lam / D := by
  field_simp
  linarith

theorem abbe (d lam n α : ℝ) (hn : 0 < n) (hs : 0 < sin α) (h : d * (sin α - sin (-α)) = lam / n) :
    d = lam / (2 * (n * sin α)) := by
  rw [sin_neg] at h
  have h1 : d * (2 * sin α) * n = lam := by
    have : d * (2 * sin α) = lam / n := by rw [← h]; ring
    rw [this]; field_simp
  rw [eq_div_iff (by positivity)]
  linarith

theorem abbe_bound (lam α : ℝ) (hl : 0 < lam) (hs : 0 < sin α) : lam / 2 ≤ lam / (2 * sin α) := by
  have h1 := sin_le_one α
  apply div_le_div_of_nonneg_left hl.le (by positivity)
  linarith

theorem axial (lam NA : ℝ) (hN : NA ≠ 0) : lam / NA = 2 * (lam / (2 * NA)) := by
  field_simp

theorem heisenberg (hh lam s : ℝ) (h0 : hh ≠ 0) (hl : lam ≠ 0) (hs : s ≠ 0) :
    hh / (2 * (hh / lam) * s) = lam / (2 * s) := by
  field_simp

theorem gauss_product (lam p w : ℝ) (hw : w ≠ 0) (hp : p ≠ 0) : w * (lam / (p * w)) = lam / p := by
  field_simp

/-! ## Worked numbers -/

theorem camera : (2.44 * 0.5 * 8 : ℝ) = 9.76 ∧ (26 : ℝ) < 2.44 * 0.5 * 22 ∧ (2.44 * 0.5 * 22 : ℝ) < 27 := by norm_num

theorem microscope : (263 : ℝ) < 500 / (2 * 0.95) ∧ (500 / (2 * 0.95) : ℝ) < (264 : ℝ) ∧
    (178 : ℝ) < 500 / (2 * 1.4) ∧ (500 / (2 * 1.4) : ℝ) < (179 : ℝ) := by norm_num

/-- electron at 10 keV: `λ² = h²/(2 m E)` with m = 9.109e-31 kg -/
theorem electron : (1.22e-11 : ℝ) ^ 2 < h ^ 2 / (2 * 9.109e-31 * (1e4 * e)) ∧
    h ^ 2 / (2 * 9.109e-31 * (1e4 * e)) < (1.23e-11 : ℝ) ^ 2 := by unfold h e; norm_num

/-- arcseconds: 1 rad = 206265 arcsec -/
theorem telescopes : (0.057 : ℝ) < 1.22 * 550e-9 / 2.4 * 206265 ∧ 1.22 * 550e-9 / 2.4 * 206265 < (0.058 : ℝ) ∧
    (46 : ℝ) < 1.22 * 550e-9 / 3e-3 * 206265 ∧ 1.22 * 550e-9 / 3e-3 * 206265 < (46.2 : ℝ) ∧
    (528 : ℝ) < 1.22 * 0.21 / 100 * 206265 ∧ 1.22 * 0.21 / 100 * 206265 < (529 : ℝ) := by norm_num

theorem moon : (64 : ℝ) < 532e-9 / π * 3.84e8 ∧ 532e-9 / π * 3.84e8 < (66 : ℝ) := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have hp := pi_pos
  have r : 532e-9 / π * 3.84e8 = 204.288 / π := by
    rw [div_mul_eq_mul_div]; norm_num
  rw [r, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

theorem sted : √(1 + 48) = 7 := by
  rw [show (1 + 48 : ℝ) = 7 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

end

end WikiPhysics.DiffractionLimit
