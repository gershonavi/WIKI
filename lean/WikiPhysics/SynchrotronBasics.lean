import Mathlib

/-!
# Synchrotron — סינכרוטרון

* `rigidity`: qvB = pv/ρ gives p = qBρ. `lhc_radius`, `lhc_momentum`: 1232 dipoles of 14.3 m at 8.33 T bend 7 TeV/c.
* `doublet`, `cell_trace`, `stable`: a focusing and a defocusing thin lens: the hand example, the trace 2 − L²/f², and |trace| < 2 ⟺ L < 2f.
* `antiproton_threshold`: 2m² + 2Em = (4m)² gives E = 7m (units c = 1).
* `beam_energy_within_error_bar`: the RF frequency difference between protons and lead ions of the same rigidity, computed for the nominal 4000 GeV/c, lies inside
  the PUBLISHED measurement 59.21 ± 0.15 (stat) ± 0.76 (syst) Hz (axiom, Wenninger 2013; the two errors are added linearly to 0.91 Hz: OUR choice).
  `injection`: 4644 Hz at 450.28 GeV/c.
  The expansion v/c ≈ 1 − (mc/p)²/2 is used, not proved here.
* `lep_loss`, `stored_energy`, `turns`: worked numbers.
-/

namespace WikiPhysics.SynchrotronBasics

noncomputable section

theorem rigidity (p q v B r : ℝ) (hv : v ≠ 0) (hr : r ≠ 0) (h : q * v * B = p * v / r) : p = q * B * r := by
  rw [eq_div_iff hr] at h
  have h1 : v * (p - q * B * r) = 0 := by linear_combination -h
  have h2 := (mul_eq_zero.mp h1).resolve_left hv
  linarith

theorem lhc_radius : 2803 < 1232 * 14.3 / (2 * Real.pi) ∧ 1232 * 14.3 / (2 * Real.pi) < 2805 := by
  have hp := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d4]
  · rw [div_lt_iff₀ (by positivity)]; linarith [Real.pi_gt_d4]

theorem lhc_momentum : (6995 : ℝ) < 0.299792 * 8.33 * 2804 ∧ (0.299792 : ℝ) * 8.33 * 2804 < 7005 := by constructor <;> norm_num

/-- thin lens and drift acting on (position, angle) -/
def lens (f : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 - p.1 / f)
def drift (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + L * p.2, p.2)

theorem doublet : (lens (-2) (drift 1 (lens 2 (1, 0)))).2 = -1 / 4 ∧ (lens 2 (drift 1 (lens (-2) (1, 0)))).2 = -1 / 4 := by
  unfold lens drift; constructor <;> norm_num

/-- trace of drift·lens(−f)·drift·lens(f), read off from the images of the two unit vectors -/
theorem cell_trace (f L : ℝ) (hf : f ≠ 0) :
    (drift L (lens (-f) (drift L (lens f (1, 0))))).1 + (drift L (lens (-f) (drift L (lens f (0, 1))))).2 = 2 - L ^ 2 / f ^ 2 := by
  unfold lens drift
  first | (field_simp; ring) | (simp; field_simp; ring)

theorem stable (f L : ℝ) (hf : 0 < f) (hL : 0 < L) : |2 - L ^ 2 / f ^ 2| < 2 ↔ L < 2 * f := by
  have h0 : 0 < L ^ 2 / f ^ 2 := by positivity
  rw [abs_lt]
  constructor
  · rintro ⟨h1, _⟩
    have h2 : L ^ 2 / f ^ 2 < 4 := by linarith
    rw [div_lt_iff₀ (by positivity)] at h2
    nlinarith
  · intro h
    have h2 : L ^ 2 / f ^ 2 < 4 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    constructor <;> linarith

theorem antiproton_threshold (E m : ℝ) (hm : m ≠ 0) (h : 2 * m ^ 2 + 2 * E * m = (4 * m) ^ 2) : E = 7 * m ∧ E - m = 6 * m := by
  have h1 : m * (E - 7 * m) = 0 := by linear_combination h / 2
  have h2 := (mul_eq_zero.mp h1).resolve_left hm
  constructor <;> linarith

/-- frequency difference in Hz: masses per charge in GeV (lead ion 193687 MeV / 82, proton), momentum per charge P in GeV -/
def deltaF (P : ℝ) : ℝ := (2.36204 ^ 2 - 0.938272 ^ 2) / (2 * P ^ 2) * 400.789e6

theorem injection : 4643 < deltaF 450.28 ∧ deltaF 450.28 < 4646 := by unfold deltaF; constructor <;> norm_num

axiom measuredDeltaF : ℝ
axiom measuredDeltaF_bar : |measuredDeltaF - 59.21| ≤ 0.91

theorem beam_energy_within_error_bar : |deltaF 4000 - 59.21| < 0.91 := by
  unfold deltaF; rw [abs_lt]; constructor <;> norm_num

theorem beam_energy_difference : |deltaF 4000 - measuredDeltaF| < 1.82 := by
  have h := abs_lt.mp beam_energy_within_error_bar
  have k := abs_le.mp measuredDeltaF_bar
  rw [abs_lt]; constructor <;> linarith [h.1, h.2, k.1, k.2]

theorem lep_loss : (3.4 : ℝ) < 88.46e-6 * 104.5 ^ 4 / 3096 ∧ (88.46e-6 : ℝ) * 104.5 ^ 4 / 3096 < 3.41 := by constructor <;> norm_num

theorem stored_energy : (3.6e8 : ℝ) < 2808 * 1.15e11 * 7e12 * 1.602e-19 ∧ (2808 : ℝ) * 1.15e11 * 7e12 * 1.602e-19 < 3.63e8 := by
  constructor <;> norm_num

theorem turns : (1.3e7 : ℝ) < 6.55e12 / 5e5 ∧ (19 : ℝ) < 6.55e12 / 5e5 / 11245 / 60 ∧ (6.55e12 : ℝ) / 5e5 / 11245 / 60 < 20 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end

end WikiPhysics.SynchrotronBasics
