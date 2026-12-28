import WikiPhysics.Basic

/-!
# Lorentz force — כוח לורנץ

* Experimental axiom: the bending radius of the LHC, 2804 m with a bar of 4 m that is OURS. It is a design value,
  so this is a consistency check of r = p/(qB) at 7 TeV and 8.33 T. `lhc_within_error_bar`.
* `no_work`: (v × B)·v = 0. `circle_x`, `circle_y`: v = v₀(cos ωt, −sin ωt) solves m v' = q v × B with ω = qB/m.
* `drift`: u = (E_y, −E_x)/B (B along z) gives E + u × B = 0. `relativity`: γ − 1/γ = γβ².
* `proton`, `electron_radius`, `spectrometer`, `motor`, `wires`, `wing`, `pressure`: worked numbers.
* `mirror_invariant`: one gyration in a slowly changing field changes K⊥ by K⊥ ΔB/B. `cyclotron_energy`: 27 MeV for 1.5 T and 0.5 m.
-/

namespace WikiPhysics.LorentzForce

noncomputable section

theorem no_work (vx vy vz bx b2 bz : ℝ) :
    (vy * bz - vz * b2) * vx + (vz * bx - vx * bz) * vy + (vx * b2 - vy * bx) * vz = 0 := by ring

theorem circle_x (v0 w t : ℝ) :
    HasDerivAt (fun s => v0 * Real.cos (w * s)) (w * (-v0 * Real.sin (w * t))) t := by
  have h1 : HasDerivAt (fun s => w * s) w t := by simpa using (hasDerivAt_id t).const_mul w
  have h2 := (h1.cos).const_mul v0
  convert h2 using 1
  ring

theorem circle_y (v0 w t : ℝ) :
    HasDerivAt (fun s => -v0 * Real.sin (w * s)) (-w * (v0 * Real.cos (w * t))) t := by
  have h1 : HasDerivAt (fun s => w * s) w t := by simpa using (hasDerivAt_id t).const_mul w
  have h2 := (h1.sin).const_mul (-v0)
  convert h2 using 1
  ring

theorem drift (Ex Ey b : ℝ) (hb : b ≠ 0) : Ex + (-Ex / b) * b = 0 ∧ Ey - (Ey / b) * b = 0 := by
  constructor
  · rw [div_mul_cancel₀ _ hb]; ring
  · rw [div_mul_cancel₀ _ hb]; ring

theorem relativity (g b : ℝ) (hg : g ≠ 0) (h : g ^ 2 * (1 - b ^ 2) = 1) : g - 1 / g = g * b ^ 2 := by
  have h1 : 1 / g = g * (1 - b ^ 2) := by
    rw [div_eq_iff hg]; linear_combination -h
  rw [h1]; ring

theorem proton : (7.9e-14 : ℝ) < e * 1e6 * 0.5 ∧ e * 1e6 * 0.5 < (8.1e-14 : ℝ) := by
  unfold e; constructor <;> norm_num

theorem electron_radius : (0.0284 : ℝ) < 9.1094e-31 * 5e6 / (e * 1e-3) ∧
    9.1094e-31 * 5e6 / (e * 1e-3) < (0.0285 : ℝ) := by unfold e; constructor <;> norm_num

/-- Bending radius of the LHC dipoles, m. -/
axiom rLHC : ℝ
/-- 2804 ± 4 m (our bar, design value). -/
axiom rLHC_bar : 2800 ≤ rLHC ∧ rLHC ≤ 2808

def rTheory : ℝ := 7e12 / (c * 8.33)

theorem lhc_within_error_bar : 2800 ≤ rTheory ∧ rTheory ≤ 2808 ∧ |rTheory - rLHC| ≤ 8 := by
  obtain ⟨h1, h2⟩ := rLHC_bar
  have a : (2800 : ℝ) ≤ rTheory := by unfold rTheory c; norm_num
  have b : rTheory ≤ (2808 : ℝ) := by unfold rTheory c; norm_num
  refine ⟨a, b, ?_⟩
  rw [abs_le]; constructor <;> linarith

def rIon (A : ℝ) : ℝ := A * 1.66054e-27 * 2e5 / (e * 0.1)

theorem spectrometer : (0.248 : ℝ) < rIon 12 ∧ rIon 12 < (0.249 : ℝ) ∧ (0.269 : ℝ) < rIon 13 ∧
    rIon 13 < (0.270 : ℝ) ∧ (0.041 : ℝ) < 2 * (rIon 13 - rIon 12) ∧ 2 * (rIon 13 - rIon 12) < (0.042 : ℝ) := by
  unfold rIon e; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem motor : (100 * 2 * (0.05 * 0.05) * 0.5 : ℝ) = 0.25 := by norm_num

theorem wires : 4 * Real.pi * 1e-7 / (2 * Real.pi * 1) = 2e-7 := by
  have hp := Real.pi_ne_zero
  rw [div_eq_iff (by positivity)]; ring

theorem wing : (60 * 250 * 50e-6 : ℝ) = 0.75 := by norm_num

theorem pressure : (3.9 : ℝ) < 1 / (2 * (4 * 3.1416e-7)) / 101325 ∧
    1 / (2 * (4 * 3.1416e-7)) / 101325 < (4 : ℝ) := by constructor <;> norm_num

theorem mirror_invariant (q m v B dB : ℝ) (hq : q ≠ 0) (hm : m ≠ 0) (hB : B ≠ 0) :
    q * Real.pi * (m * v / (q * B)) ^ 2 * (q * B / (2 * Real.pi * m)) * dB = 1 / 2 * m * v ^ 2 / B * dB := by
  have hp := Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring)

theorem cyclotron_energy : |((1.602177e-19 * 1.5 * 0.5) ^ 2 / (2 * 1.67262e-27) / 1.602177e-13 : ℝ) - 26.9| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num

theorem loss_cone (s : ℝ) (hs : 0 < s) (h : s ^ 2 = 1 - 1 / 50) : |(1 - s) - 0.01| < 0.0002 := by
  have h1 : (0.98985 : ℝ) < s := by
    by_contra hc
    push_neg at hc
    nlinarith
  have h2 : s < (0.99005 : ℝ) := by
    by_contra hc
    push_neg at hc
    nlinarith
  rw [abs_lt]; constructor <;> linarith

end

end WikiPhysics.LorentzForce
