import WikiPhysics.Basic

/-!
# Brown dwarf desert (מדבר הננסים החומים)

**No experimental axiom.** The desert is an observed *deficit* (Grether & Lineweaver 2006:
fewer than 1% of Sun-like stars have a brown-dwarf companion with `P < 5 yr`, against
`11 ± 2%` stellar and `5 ± 2%` planetary companions), but no accepted theory predicts that
number, so there is nothing to compare a definition with. The file checks the exact
algebra and the arithmetic used in the article:
* the radial-velocity semi-amplitude: from Kepler's third law
  `4π² a³ = G(M+m)P²` and `K (M+m) P = 2π a m` follows `K³ P (M+m)² = 2π G m³`;
* Kepler's law in solar units: a 5 AU orbit around one solar mass has `P = √125 ≈ 11.18 yr`;
* mass conversions with `M_sun / M_J = 1047.57`: 13 and 80 Jupiter masses in solar masses,
  and 0.075 solar masses in Jupiter masses;
* the Hill radius of a 30 M_J companion is `≈ 0.212 a`;
* the thermal gap-opening criterion `q > 3h³` with `h = 0.05` is met by Jupiter;
* in a disk 30 times the minimum-mass nebula (`Q = (55.7/30) r^{-1/4}`) the radius where
  `Q = 1` is `(55.7/30)⁴ ≈ 11.9 AU`.
-/

namespace WikiPhysics.BrownDwarfDesert

open Real

/-- Radial-velocity semi-amplitude (circular, edge-on orbit), in multiplied form:
from `K (M+m) P = 2π a m` (star speed on its circle of radius `a m/(M+m)`) and Kepler's
third law `4π² a³ = G (M+m) P²` follows `K³ P (M+m)² = 2π G m³`. -/
theorem rv_semi_amplitude_cubed (G M m a P K : ℝ) (hP : 0 < P) (hM : 0 < M + m)
    (hK : K * ((M + m) * P) = 2 * π * a * m)
    (hkepler : a ^ 3 * (4 * π ^ 2) = G * (M + m) * P ^ 2) :
    K ^ 3 * (P * (M + m) ^ 2) = 2 * π * G * m ^ 3 := by
  have h1 : (K * ((M + m) * P)) ^ 3 = (2 * π * a * m) ^ 3 := by rw [hK]
  have hne : (M + m) * P ^ 2 * (4 * π ^ 2) ≠ 0 := by
    have := Real.pi_pos; positivity
  apply mul_right_cancel₀ hne
  linear_combination (4 * π ^ 2) * h1 + (8 * π ^ 3 * m ^ 3) * hkepler

/-- Period of a 5 AU orbit around one solar mass: `P² = a³ = 125` (years). -/
theorem period_5AU : (11.18:ℝ) < Real.sqrt 125 ∧ Real.sqrt 125 < 11.181 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `M_sun / M_J`. -/
def ratio : ℝ := 1047.57

theorem deuterium_limit_in_solar : (0.0124:ℝ) < 13 / ratio ∧ 13 / ratio < 0.0125 := by
  unfold ratio; constructor <;> norm_num

theorem hydrogen_limit_in_solar : (0.0763:ℝ) < 80 / ratio ∧ 80 / ratio < 0.0764 := by
  unfold ratio; constructor <;> norm_num

theorem hydrogen_limit_in_jupiter : (78.5:ℝ) < 0.075 * ratio ∧ 0.075 * ratio < 78.6 := by
  unfold ratio; constructor <;> norm_num

/-- Hill radius `r_H/a = (q/3)^{1/3}` of a 30 M_J companion, as a cube. -/
theorem hill_30MJ : (0.2121:ℝ) ^ 3 < 30 / ratio / 3 ∧ 30 / ratio / 3 < (0.2122:ℝ) ^ 3 := by
  unfold ratio; constructor <;> norm_num

/-- Thermal criterion: Jupiter (`q = 1/1047.57`) exceeds `3 h³` for `h = 0.05`. -/
theorem jupiter_opens_gap : 3 * (0.05:ℝ) ^ 3 < 1 / ratio := by
  unfold ratio; norm_num

/-- Critical mass of the thermal criterion in Jupiter masses: `3h³ · 1047.57 ≈ 0.39`. -/
theorem thermal_mass : (0.39:ℝ) < 3 * (0.05:ℝ) ^ 3 * ratio ∧ 3 * (0.05:ℝ) ^ 3 * ratio < 0.40 := by
  unfold ratio; constructor <;> norm_num

/-- Radius where `Q = 1` in a 30 × MMSN disk. -/
theorem toomre_radius : (11.8:ℝ) < (55.7 / 30) ^ 4 ∧ (55.7 / 30:ℝ) ^ 4 < 11.9 := by
  constructor <;> norm_num

end WikiPhysics.BrownDwarfDesert
