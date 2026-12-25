import WikiPhysics.Basic

/-!
# Birkeland currents — sheet current from a magnetometer jump, flux-tube mapping

Ampère's law across an infinite current sheet: the tangential field jumps by ΔB = μ₀K, where K is
the sheet current per unit length (A/m). Along a thin flux tube ∇·j = 0 and ∇·B = 0 give j∥/B
constant, so the current density grows in proportion to B towards the ionosphere.
Here μ₀ is taken as 4π × 10⁻⁷ N/A² (it differs from the exact SI value only in the tenth digit).

* Experimental axiom: the jump in the transverse field measured by low-orbit satellites crossing
  the auroral current sheets, with *our* bar 100–1000 nT (quiet to active conditions; not a single
  measurement).
* `sheet_current`: for every ΔB in the bar, K = ΔB/μ₀ lies between 0.079 and 0.80 A/m.
* `example_density`: ΔB = 300 nT spread over a sheet 333 km wide gives j = K/width between 0.71
  and 0.72 μA/m².
* `dipole_amplification`: on the L = 6 dipole field line the footpoint is at cos²λ = 1/6, where
  B/B_eq = √(1 + 3 sin²λ)·L³ = √(1 + 3·5/6)·216 = √3.5·216, between 404 and 405.
* `parallel_force`: two 1 MA currents 1000 km apart attract with μ₀I²/(2πd) = 0.2 N per metre.
* `joule_heating`: Pedersen conductance 10 S and electric field 50 mV/m give Σ_P E² = 0.025 W/m².
-/

namespace WikiPhysics.BirkelandCurrent

noncomputable def mu0 : ℝ := 4 * Real.pi * 1e-7

def barDB : Bar := ⟨100e-9, 1000e-9⟩
axiom dB : ℝ
axiom dB_measured : barDB.mem dB

theorem sheet_current (b : ℝ) (hb : barDB.mem b) : 0.079 < b / mu0 ∧ b / mu0 < 0.80 := by
  obtain ⟨h1, h2⟩ := hb
  norm_num [barDB] at h1 h2
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hpos : 0 < mu0 := by unfold mu0; positivity
  unfold mu0 at *
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem example_density :
    0.71e-6 < 300e-9 / mu0 / 333e3 ∧ 300e-9 / mu0 / 333e3 < 0.72e-6 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have e : 300e-9 / mu0 / 333e3 = (300e-9 / (4e-7 * 333e3)) / Real.pi := by
    unfold mu0; field_simp <;> ring
  rw [e]
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp]; norm_num; nlinarith
  · rw [div_lt_iff₀ hp]; norm_num; nlinarith

theorem dipole_amplification :
    404 < Real.sqrt (1 + 3 * (5 / 6)) * 6 ^ 3 ∧ Real.sqrt (1 + 3 * (5 / 6)) * 6 ^ 3 < 405 := by
  have s1 : (1.8708 : ℝ) < Real.sqrt (1 + 3 * (5 / 6)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (1 + 3 * (5 / 6)) < (1.8709 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

theorem parallel_force : mu0 * (1e6) ^ 2 / (2 * Real.pi * 1e6) = 0.2 := by
  unfold mu0
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp <;> ring

theorem joule_heating : (10 : ℝ) * 0.05 ^ 2 = 0.025 := by norm_num

end WikiPhysics.BirkelandCurrent
