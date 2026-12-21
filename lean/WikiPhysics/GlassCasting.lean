import WikiPhysics.Basic

/-!
# Glass casting — the annealing point, and why thick castings cool for months

* Experimental axiom: annealing point (η = 10¹² Pa·s) of NIST SRM 717a, 513 ± 6 °C — an
  *information value* of the certificate, not a certified one (stated honestly).
* Within (consistency — the information values come from this fit): the low-temperature
  Fulcher fit −3.012 + 5495.3/(t − 148.1) solved for log₁₀ η = 12 gives 514.2 °C.
* Excluded: the certified *high-temperature* Fulcher equation, extrapolated eight decades
  below its range, gives 525.7 °C — a real failure of extrapolation, outside the bar; also
  the strain point (470 °C) and the softening point (719 °C).
* Calculations: the allowed cooling rate of a slab of thickness L, q = 12κ(1−ν)σ/(EαL²)
  (κ = 5×10⁻⁷ m²/s, ν = 0.22, σ = 5 MPa, E = 70 GPa, α = 9×10⁻⁶ /K): 2.5 cm → 213–214 K/h,
  10 cm → 13.3–13.4 K/h, 60 cm → 0.37–0.38 K/h; and the L² scaling (×16 for ×4 thickness).
-/

namespace WikiPhysics.GlassCasting

axiom tAnneal : ℝ
axiom srm717a_annealing_info : (pm 513 6).mem tAnneal

theorem low_temperature_fit_within_error_bar : (pm 513 6).mem (148.1 + 5495.3 / (12 + 3.012)) := by
  constructor <;> norm_num

theorem high_temperature_fit_extrapolated_excluded :
    ¬ (pm 513 6).mem (192.462 + 4852.2 / (12 + 2.5602)) := by
  rintro ⟨_, h⟩; norm_num at h

theorem strain_point_excluded : ¬ (pm 513 6).mem (470 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem softening_point_excluded : ¬ (pm 513 6).mem (719 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- Allowed cooling rate in K/h. -/
noncomputable def qmax (L : ℝ) : ℝ := 12 * 5e-7 * 0.78 * 5e6 / (70e9 * 9e-6 * L ^ 2) * 3600

theorem rate_2_5cm : 213 < qmax 0.025 ∧ qmax 0.025 < 214 := by
  unfold qmax; constructor <;> norm_num

theorem rate_10cm : 13.3 < qmax 0.1 ∧ qmax 0.1 < 13.4 := by
  unfold qmax; constructor <;> norm_num

theorem rate_60cm : 0.37 < qmax 0.6 ∧ qmax 0.6 < 0.38 := by
  unfold qmax; constructor <;> norm_num

theorem thickness_squared_scaling : qmax 0.025 = 16 * qmax 0.1 := by
  unfold qmax; norm_num

end WikiPhysics.GlassCasting
