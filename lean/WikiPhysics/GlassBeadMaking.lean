import WikiPhysics.Basic

/-!
# Glass bead making — compatible expansion, dichroic films, and a crown glass's index

* Experimental axiom: catalog refractive index of the borosilicate crown SCHOTT N-BK7 at the
  helium d line, n_d = 1.51680, read with the rounding of its last digit (± 0.000005) — a
  rounding-only bar, stated honestly.
* Within (consistency — the coefficients are a fit to the same data): the catalog Sellmeier
  formula (B = 1.03961212, 0.231792344, 1.01046945; C = 0.00600069867, 0.0200179144,
  103.560653 μm²) at 587.5618 nm gives 1.5167995–1.5168005.
* Excluded: fused silica (1.4585), the fluorophosphate N-FK51A (1.48656) and the 1.545
  minimum of EU lead crystal — the "sparkle" of lead-crystal beads is a higher index.
* Calculations: expansion-mismatch stress E Δα ΔT/(1−ν) for COE 104 on 96 (32.3 MPa) and on
  33 (286.7 MPa); Fresnel reflectance of N-BK7 (4.21–4.22 %); the first-order dichroic
  reflection 2nd = 552 nm of a 115 nm film with n = 2.4; the rounding times η r/γ of an edge
  (33 s) and a hole (167 s) at η = 10⁵ Pa·s.
-/

namespace WikiPhysics.GlassBeadMaking

axiom nd : ℝ
axiom schott_catalog : (pm 1.51680 0.000005).mem nd

noncomputable def nsq (l : ℝ) : ℝ :=
  1 + 1.03961212 * l ^ 2 / (l ^ 2 - 0.00600069867) + 0.231792344 * l ^ 2 / (l ^ 2 - 0.0200179144)
    + 1.01046945 * l ^ 2 / (l ^ 2 - 103.560653)

lemma sqrt_between {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ^ 2 < x) (h2 : x < b ^ 2) :
    a < Real.sqrt x ∧ Real.sqrt x < b := by
  have hx : 0 ≤ x := le_trans (sq_nonneg a) h1.le
  constructor
  · have h := Real.sqrt_lt_sqrt (sq_nonneg a) h1
    rwa [Real.sqrt_sq ha] at h
  · have h := Real.sqrt_lt_sqrt hx h2
    rwa [Real.sqrt_sq hb] at h

theorem sellmeier_within_error_bar : (pm 1.51680 0.000005).mem (Real.sqrt (nsq 0.5875618)) := by
  have h := sqrt_between (x := nsq 0.5875618) (a := 1.5167995) (b := 1.5168005)
    (by norm_num) (by norm_num) (by norm_num [nsq]) (by norm_num [nsq])
  constructor <;> linarith [h.1, h.2]

theorem fused_silica_excluded : ¬ (pm 1.51680 0.000005).mem (1.4585 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem fluorophosphate_excluded : ¬ (pm 1.51680 0.000005).mem (1.48656 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem lead_crystal_minimum_excluded : ¬ (pm 1.51680 0.000005).mem (1.545 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem coe_104_on_96_MPa :
    (32.3 : ℝ) < 70e9 * 0.8e-6 * 450 / 0.78 / 1e6 ∧ (70e9 : ℝ) * 0.8e-6 * 450 / 0.78 / 1e6 < 32.4 := by
  constructor <;> norm_num

theorem coe_104_on_33_MPa :
    (286.7 : ℝ) < 70e9 * 7.1e-6 * 450 / 0.78 / 1e6 ∧ (70e9 : ℝ) * 7.1e-6 * 450 / 0.78 / 1e6 < 286.8 := by
  constructor <;> norm_num

theorem fresnel_nbk7 :
    (0.0421 : ℝ) < ((1.5168 - 1) / (1.5168 + 1)) ^ 2 ∧ ((1.5168 - 1 : ℝ) / (1.5168 + 1)) ^ 2 < 0.0422 := by
  constructor <;> norm_num

theorem dichroic_normal_peak : (2 : ℝ) * 2.4 * 115 = 552 := by norm_num

theorem edge_rounding_time : (1e5 : ℝ) * 1e-4 / 0.3 < 34 ∧ (33 : ℝ) < 1e5 * 1e-4 / 0.3 := by
  constructor <;> norm_num

theorem hole_closing_time : (166 : ℝ) < 1e5 * 5e-4 / 0.3 ∧ (1e5 : ℝ) * 5e-4 / 0.3 < 167 := by
  constructor <;> norm_num

end WikiPhysics.GlassBeadMaking
