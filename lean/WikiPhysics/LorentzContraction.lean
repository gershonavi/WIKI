import WikiPhysics.Basic

/-!
# Lorentz contraction (התכווצות לורנץ)

Exact statements:
* `simultaneous_marks`: two marks at the same `t` give `x₂' - x₁' = γ (x₂ - x₁)`;
* `light_along_rod`: the round trip of light along a moving rod plus time dilation gives `L₀ = γ L`;
* `equal_arms`: a parallel arm shortened by `γ` has the same round-trip time as the transverse arm;
* `wire_charge`: `γ - 1/γ = γ β²`, the charge of a neutral wire seen by a moving charge;
* the worked numbers (train, ladder, tilted rod, station, Earth, wire, undulator).

Experiment (axioms):
* `fringe`: Michelson-Morley 1887; the largest displacement they reported was 0.02 of a fringe. That upper limit is used
  as a symmetric bar around zero; this reading as a bar is OURS.
  `no_contraction_outside_error_bar`: the 0.44 expected without contraction is excluded; zero shift is inside the bar.
* `muonFactor`: Frisch and Smith 1963, 8.8 ± 0.8 (published). `mountain_in_muon_frame` turns it into a contracted height.

Not checked: the Terrell-Penrose appearance, the Ehrenfest disc, the resonator limits.
-/

namespace WikiPhysics.LorentzContraction

noncomputable section

theorem simultaneous_marks (g v t x₁ x₂ : ℝ) :
    g * (x₂ - v * t) - g * (x₁ - v * t) = g * (x₂ - x₁) := by ring

/-- `T` is the round-trip time on the ground, `g` the Lorentz factor. -/
theorem light_along_rod (c v L L₀ T g : ℝ) (hc : c ≠ 0) (hg : g ^ 2 * (c ^ 2 - v ^ 2) = c ^ 2)
    (h1 : T * (c ^ 2 - v ^ 2) = 2 * L * c) (h2 : T * c = g * (2 * L₀)) : L₀ = g * L := by
  have h : c ^ 2 * L₀ = c ^ 2 * (g * L) := by
    linear_combination (-L₀) * hg - (g * (c ^ 2 - v ^ 2) / 2) * h2 + (g * c / 2) * h1
  exact mul_left_cancel₀ (pow_ne_zero 2 hc) h

theorem round_trip (c v L : ℝ) (h1 : c - v ≠ 0) (h2 : c + v ≠ 0) :
    (L / (c - v) + L / (c + v)) * ((c - v) * (c + v)) = 2 * L * c := by
  field_simp
  ring

theorem equal_arms (c v L g : ℝ) (hc : c ≠ 0) (h0 : g ≠ 0) (hd : c ^ 2 - v ^ 2 ≠ 0)
    (hg : g ^ 2 * (c ^ 2 - v ^ 2) = c ^ 2) : L * c / (g * (c ^ 2 - v ^ 2)) = L * g / c := by
  rw [div_eq_div_iff (mul_ne_zero h0 hd) hc]
  linear_combination (-L) * hg

theorem wire_charge (g b : ℝ) (h0 : g ≠ 0) (h : g ^ 2 * (1 - b ^ 2) = 1) : g - 1 / g = g * b ^ 2 := by
  have h1 : 1 / g = g * (1 - b ^ 2) := by
    rw [div_eq_iff h0]; linear_combination -h
  rw [h1]; ring

theorem train : (1.25 : ℝ) ^ 2 * (1 - 0.6 ^ 2) = 1 ∧ (100 : ℝ) / 1.25 = 80 ∧ (1.25 : ℝ) * 0.6 * 80 = 60 ∧
    (100 : ℝ) - 0.6 * 60 = 80 / 1.25 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem ladder : (10 : ℝ) / 1.25 = 8 ∧ (8 : ℝ) / 1.25 = 6.4 ∧ (1.25 : ℝ) * 0.6 * 8 = 6 ∧ (6.4 : ℝ) + 0.6 * 6 = 10 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- squared length of the tilted rod: 0.5 · 0.8² + 0.5 = 0.82, between 0.905² and 0.906² -/
theorem tilted : (0.5 : ℝ) * 0.8 ^ 2 + 0.5 = 0.82 ∧ (0.905 : ℝ) ^ 2 < 0.82 ∧ (0.82 : ℝ) < 0.906 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem small_speeds :
    (3.5e-8 : ℝ) < 109 * (7660 / 299792458) ^ 2 / 2 ∧ (109 : ℝ) * (7660 / 299792458) ^ 2 / 2 < 3.6e-8 ∧
    (0.062 : ℝ) < 12742000 * (29800 / 299792458) ^ 2 / 2 ∧ (12742000 : ℝ) * (29800 / 299792458) ^ 2 / 2 < 0.064 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- copper, 1 mm², 8.5e28 electrons per m³, 10 A: the excess line charge is half an electron per metre -/
theorem wire_example :
    (13600 : ℝ) < 8.5e28 * 1.602176634e-19 * 1e-6 ∧
    (0.50 : ℝ) < (8.5e28 * 1.602176634e-19 * 1e-6) * (10 / (8.5e28 * 1.602176634e-19 * 1e-6) / 299792458) ^ 2 / 1.602176634e-19 ∧
    ((8.5e28 * 1.602176634e-19 * 1e-6) * (10 / (8.5e28 * 1.602176634e-19 * 1e-6) / 299792458) ^ 2 / 1.602176634e-19 : ℝ) < 0.52 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem undulator : (2.89e-10 : ℝ) < 0.02 / (2 * 5871 ^ 2) ∧ (0.02 : ℝ) / (2 * 5871 ^ 2) < 2.91e-10 := by
  constructor <;> norm_num

/-! ## Michelson-Morley -/

/-- expected shift without contraction: arm 11 m, wavelength 500 nm, (v/c)² = 1e-8 -/
def expectedShift : ℝ := 2 * 11 / 5e-7 * 1e-8

theorem expected_value : expectedShift = 0.44 := by unfold expectedShift; norm_num

axiom fringe : ℝ
axiom fringe_bar : (pm 0 0.02).mem fringe

theorem no_contraction_outside_error_bar : ¬ (pm 0 0.02).mem expectedShift := by
  rw [expected_value]
  intro h
  have h2 : (0.44 : ℝ) ≤ 0 + 0.02 := h.2
  norm_num at h2

theorem gap_to_expected : (0.4 : ℝ) < expectedShift - fringe := by
  have h2 : fringe ≤ (0 + 0.02 : ℝ) := fringe_bar.2
  rw [expected_value]; linarith

theorem contraction_within_error_bar : (pm 0 0.02).mem 0 := by
  constructor <;> norm_num

/-! ## Muons and the mountain -/

axiom muonFactor : ℝ
axiom muonFactor_bar : (pm 8.8 0.8).mem muonFactor

theorem predicted_within_error_bar : |8.4 - muonFactor| ≤ 1.2 := by
  have h1 : (8.8 - 0.8 : ℝ) ≤ muonFactor := muonFactor_bar.1
  have h2 : muonFactor ≤ (8.8 + 0.8 : ℝ) := muonFactor_bar.2
  rw [abs_le]
  constructor <;> linarith

theorem mountain_in_muon_frame : (198 : ℝ) < 1907 / muonFactor ∧ 1907 / muonFactor < (239 : ℝ) := by
  have h1 : (8.8 - 0.8 : ℝ) ≤ muonFactor := muonFactor_bar.1
  have h2 : muonFactor ≤ (8.8 + 0.8 : ℝ) := muonFactor_bar.2
  have h0 : (0 : ℝ) < muonFactor := by linarith [show (0 : ℝ) < 8.8 - 0.8 by norm_num]
  constructor
  · rw [lt_div_iff₀ h0]; linarith
  · rw [div_lt_iff₀ h0]; linarith

end

end WikiPhysics.LorentzContraction
