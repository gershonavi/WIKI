import WikiPhysics.Basic

/-!
# Aether drag hypothesis — the Fresnel drag coefficient and the 1887 null result

* Experimental axiom: Michelson & Morley (1886), repetition of Fizeau's experiment with water:
  drag coefficient f = 0.434 ± 0.02.
* Within: Fresnel's coefficient 1 − 1/n² for n = 1.333 is 0.4372, inside the bar. Relativity
  (von Laue 1907) gives the same coefficient from velocity addition; the exact identity
  (c/n + v)/(1 + v/(nc)) = c/n + v(1 − 1/n²)/(1 + v/(nc)) is proved below.
* Excluded: complete (Stokes) drag f = 1 and no drag f = 0.
* Michelson–Morley 1887 (arithmetic): with L = 11 m, λ = 500 nm, v = 30 km/s the expected shift
  2Lv²/(λc²) is ≈ 0.44 fringe; an observed bound of 0.02 fringe forces v ≤ 6.4 km/s.
* Michelson–Gale–Pearson 1925 (arithmetic): 4AΩ sin φ/(λc) with A = 612.648 m × 339.242 m,
  Ω = 7.2921·10⁻⁵ s⁻¹, sin φ = 0.66610, λ = 570 nm gives ≈ 0.236 fringe (observed 0.230 ± 0.005;
  the published prediction was 0.236 ± 0.002, agreement at about one combined standard deviation).
-/

namespace WikiPhysics.AetherDrag

def fizeauWater : Bar := ⟨0.434 - 0.02, 0.434 + 0.02⟩

axiom dragCoefficient : ℝ
axiom fizeau_measured : fizeauWater.mem dragCoefficient

theorem fresnel_within_error_bar : fizeauWater.mem (1 - 1 / 1.333 ^ 2) := by
  show (0.434 - 0.02 : ℝ) ≤ 1 - 1 / 1.333 ^ 2 ∧ (1 - 1 / 1.333 ^ 2 : ℝ) ≤ 0.434 + 0.02
  constructor <;> norm_num

theorem stokes_excluded : ¬ fizeauWater.mem 1 := by
  rintro ⟨_, h⟩
  have h' : (1 : ℝ) ≤ 0.434 + 0.02 := h
  norm_num at h'

theorem no_drag_excluded : ¬ fizeauWater.mem 0 := by
  rintro ⟨h, _⟩
  have h' : (0.434 - 0.02 : ℝ) ≤ 0 := h
  norm_num at h'

/-- Exact relativistic velocity addition reorganised: the Fresnel term appears exactly. -/
theorem velocity_addition (c n v D : ℝ) (hc : c ≠ 0) (hn : n ≠ 0) (hd : D ≠ 0)
    (hD : D = 1 + v / (n * c)) :
    (c / n + v) / D = c / n + v * (1 - 1 / n ^ 2) / D := by
  rw [eq_comm, add_div' _ _ _ hd]
  congr 1
  rw [hD]
  field_simp
  ring

theorem mm_expected_shift :
    (0.44 : ℝ) ≤ 2 * 11 * (3e4) ^ 2 / (5e-7 * 299792458 ^ 2) ∧
    2 * 11 * (3e4 : ℝ) ^ 2 / (5e-7 * 299792458 ^ 2) ≤ 0.441 := by
  constructor <;> norm_num

theorem mm_speed_bound (v : ℝ) (hv : 0 ≤ v)
    (h : 2 * 11 * v ^ 2 / (5e-7 * 299792458 ^ 2) ≤ 0.02) : v ≤ 6400 := by
  rw [div_le_iff₀ (by norm_num)] at h
  nlinarith

theorem mgp_prediction :
    (0.236 : ℝ) ≤ 4 * (612.648 * 339.242) * 7.2921e-5 * 0.66610 / (5.7e-7 * 299792458) ∧
    4 * (612.648 * 339.242 : ℝ) * 7.2921e-5 * 0.66610 / (5.7e-7 * 299792458) ≤ 0.237 := by
  constructor <;> norm_num

end WikiPhysics.AetherDrag
