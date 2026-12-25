import WikiPhysics.Basic

/-!
# Bird flight — drag curve, best glide and hovering power

Drag of a bird in steady flight: D(V) = A V² + B/V², with parasite term A = ½ρSC_D0 and induced
term B = 2W²/(ρπb²) (elliptic loading). The minimum is D_min = 2√(AB) at V_md = (B/A)^{1/4}; the
weight cancels in the best glide ratio, (L/D)_max = ½√(π AR / C_D0) with AR = b²/S.
Hovering (actuator disk of area πb²/4): ideal induced power P = √(W³/(2ρA_disk)).

* Experimental axiom: the record stoop speed of a peregrine falcon, 389 km/h (108.2 m/s), with
  *our* bar ± 10 %: it is a single record with no stated error. `falcon_drag_area` propagates it:
  a 1 kg falcon reaching that speed as terminal velocity needs a drag area C_D A = 2mg/(ρV²)
  between 1.1 × 10⁻³ and 1.7 × 10⁻³ m². This is propagation, not a test.
* `drag_lower_bound`: (AV² + B/V²)² ≥ 4AB for A, B, V > 0 (so D ≥ 2√(AB)).
* `speed_ratio`: if V_md⁴ = B/A and V_mp⁴ = B/(3A) then (V_mp/V_md)⁴ = 1/3.
* `best_glide_example`: AR = 15 and C_D0 = 0.02 give (L/D)² = 15π/(4·0.02) between 24² and 24.5².
* `hover_example`: a 4 g hummingbird with 11 cm span needs between 0.050 and 0.052 W of ideal
  induced power (P² = W³/(2ρ π 0.055²), g = 9.81).
-/

namespace WikiPhysics.BirdFlight

def barStoop : Bar := ⟨0.9 * 108.18, 1.1 * 108.18⟩
axiom vStoop : ℝ
axiom vStoop_measured : barStoop.mem vStoop

theorem falcon_drag_area (v : ℝ) (hv : barStoop.mem v) :
    1.1e-3 < 2 * 1 * 9.81 / (1.225 * v ^ 2) ∧ 2 * 1 * 9.81 / (1.225 * v ^ 2) < 1.7e-3 := by
  obtain ⟨h1, h2⟩ := hv
  norm_num [barStoop] at h1 h2
  have v2a : (97.362 : ℝ) ^ 2 ≤ v ^ 2 := by nlinarith
  have v2b : v ^ 2 ≤ (118.998 : ℝ) ^ 2 := by nlinarith
  have hpos : 0 < 1.225 * v ^ 2 := by nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem drag_lower_bound (A B V : ℝ) (hA : 0 < A) (hB : 0 < B) (hV : 0 < V) :
    4 * A * B ≤ (A * V ^ 2 + B / V ^ 2) ^ 2 := by
  have hV2 : V ^ 2 ≠ 0 := by positivity
  have hy : A * V ^ 2 * (B / V ^ 2) = A * B := by field_simp <;> ring
  nlinarith [sq_nonneg (A * V ^ 2 - B / V ^ 2)]

theorem speed_ratio (A B Vmd Vmp : ℝ) (hA : 0 < A) (hB : 0 < B)
    (h1 : Vmd ^ 4 = B / A) (h2 : Vmp ^ 4 = B / (3 * A)) : (Vmp / Vmd) ^ 4 = 1 / 3 := by
  have hm : Vmd ^ 4 ≠ 0 := by rw [h1]; positivity
  rw [div_pow, h1, h2]; field_simp <;> ring

theorem best_glide_example :
    (24 : ℝ) ^ 2 < 15 * Real.pi / (4 * 0.02) ∧ 15 * Real.pi / (4 * 0.02) < (24.5 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem hover_example :
    (0.050 : ℝ) ^ 2 < (0.004 * 9.81) ^ 3 / (2 * 1.225 * (Real.pi * 0.055 ^ 2)) ∧
    (0.004 * 9.81) ^ 3 / (2 * 1.225 * (Real.pi * 0.055 ^ 2)) < (0.052 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hpos : (0 : ℝ) < 2 * 1.225 * (Real.pi * 0.055 ^ 2) := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end WikiPhysics.BirdFlight
