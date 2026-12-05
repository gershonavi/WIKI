import WikiPhysics.Basic

/-!
# Entropy (order and disorder)

Checks for the Hebrew article "אנטרופיה (סדר ואי-סדר)":

* the box with two halves: `C(4,2) = 6` of `2⁴ = 16` arrangements are even, `C(10,5) = 252` of 1024;
  the probability that all of 100 particles are found in one given half is `2⁻¹⁰⁰ < 10⁻³⁰`;
* Clausius's inequality `Q_H/T_H - Q_C/T_C ≤ 0` follows from the Carnot bound on the work;
* entropies of melting and boiling of water: `6010/273.15 ≈ 22.0` and `40660/373.15 ≈ 109` J/(mol K);
* spin-½ paramagnet: `S/k = ln(2 cosh x) - x tanh x` with `x = μB/(kT)`; its derivative is
  `-x/cosh² x < 0` for `x > 0`; adiabatic demagnetization keeps `B/T` fixed:
  2 K × (0.01 T / 5 T) = 4 mK;
* close packing of spheres: `π/(3√2) ≈ 0.7405`.
-/

namespace WikiPhysics.EntropyOrder

open WikiPhysics

/-! ## Particles in a box -/

theorem even_four : Nat.choose 4 2 = 6 ∧ 2 ^ 4 = 16 := by decide

theorem even_ten : Nat.choose 10 5 = 252 ∧ 2 ^ 10 = 1024 := by decide

/-- All 100 particles in a given half: probability `2⁻¹⁰⁰ ≈ 7.9 × 10⁻³¹`. -/
theorem all_left : (1 / 2 : ℝ) ^ 100 < 1e-30 := by norm_num

/-! ## Clausius's inequality -/

/-- If an engine's work never exceeds the Carnot value, `∮ δQ/T ≤ 0`. -/
theorem clausius (QH QC TH TC : ℝ) (hH : 0 < TH) (hC : 0 < TC)
    (hW : QH - QC ≤ (1 - TC / TH) * QH) : QH / TH - QC / TC ≤ 0 := by
  have h1 : TC / TH * QH ≤ QC := by linarith
  have h2 : QH / TH ≤ QC / TC := by
    rw [div_le_div_iff₀ hH hC]
    have := mul_le_mul_of_nonneg_left h1 hH.le
    have e : TH * (TC / TH * QH) = QH * TC := by field_simp <;> ring
    linarith
  linarith

/-! ## Phase changes of water -/

theorem water_fusion : (21.9 : ℝ) < 6010 / 273.15 ∧ (6010 : ℝ) / 273.15 < 22.1 := by
  constructor <;> norm_num

theorem water_vaporization : (108.9 : ℝ) < 40660 / 373.15 ∧ (40660 : ℝ) / 373.15 < 109.1 := by
  constructor <;> norm_num

/-! ## Spin-½ paramagnet and adiabatic demagnetization -/

/-- Spin entropy per ion in units of `k_B`, as a function of `x = μB/(k_B T)`. -/
noncomputable def spinS (x : ℝ) : ℝ := Real.log (2 * Real.cosh x) - x * (Real.sinh x / Real.cosh x)

theorem spinS_deriv (x : ℝ) : HasDerivAt spinS (-x / Real.cosh x ^ 2) x := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have h1 : HasDerivAt (fun y => Real.log (2 * Real.cosh y)) (2 * Real.sinh x / (2 * Real.cosh x)) x :=
    ((Real.hasDerivAt_cosh x).const_mul 2).log (by positivity)
  have h2 : HasDerivAt (fun y => Real.sinh y / Real.cosh y)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc.ne'
  have h := h1.sub ((hasDerivAt_id x).mul h2)
  have k : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have := Real.cosh_sq_sub_sinh_sq x
    nlinarith
  have hd : -x / Real.cosh x ^ 2 = 2 * Real.sinh x / (2 * Real.cosh x) -
      (1 * (Real.sinh x / Real.cosh x) +
        id x * ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2)) := by
    rw [k]
    simp only [id]
    field_simp
    ring
  rw [hd]
  exact h

/-- The entropy decreases as `x = μB/kT` grows (stronger field or lower temperature). -/
theorem spinS_deriv_neg (x : ℝ) (hx : 0 < x) : -x / Real.cosh x ^ 2 < 0 := by
  have : 0 < Real.cosh x ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (by linarith) this

/-- With no field the two spin states are equally likely: `S = ln 2`. -/
theorem spinS_zero : spinS 0 = Real.log 2 := by
  simp [spinS]

/-- Isentropic demagnetization: `B_i/T_i = B_f/T_f`, so `T_f = T_i B_f/B_i`. -/
theorem demag (Bi Bf Ti Tf : ℝ) (hBi : Bi ≠ 0) (hTi : Ti ≠ 0) (hTf : Tf ≠ 0)
    (h : Bi / Ti = Bf / Tf) : Tf = Ti * Bf / Bi := by
  field_simp at h ⊢
  linarith

theorem demag_example : (2 : ℝ) * 0.01 / 5 = 0.004 := by norm_num

/-! ## Close packing -/

theorem close_packing : (0.7404 : ℝ) < Real.pi / (3 * Real.sqrt 2) ∧
    Real.pi / (3 * Real.sqrt 2) < 0.7405 := by
  have s1 : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < (1.41422 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hs : 0 < 3 * Real.sqrt 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

end WikiPhysics.EntropyOrder
