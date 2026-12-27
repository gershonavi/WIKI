import WikiPhysics.Basic

/-!
# Dimensional analysis (ניתוח ממדים)

Checks of the worked examples of the article.

* **Rayleigh's method as linear algebra**: for each example the homogeneity conditions on the
  exponents are a linear system, and we prove that its solution is unique and equals the one in the
  article: pendulum `T ∝ l^{1/2} m^0 g^{-1/2}`, Kepler `T ∝ a^{3/2} (GM)^{-1/2}`,
  Taylor's blast wave `R ∝ E^{1/5} ρ^{-1/5} t^{2/5}`, Planck length `ħ^{1/2} G^{1/2} c^{-3/2}`.
* **Buckingham π for the sphere drag**: the (M, L, T) exponent columns of `ρ, v, D` have
  determinant 1 (so the rank is 3 and there are 5 − 3 = 2 groups); the exponent vectors of
  `F/(ρ v² D²)` and `μ/(ρ v D)` are in the null space of the dimension matrix.
* **Numbers**: 60 km/h = 50/3 m/s; pendulum period `2π√(1/9.81) ∈ (2.00, 2.01)` s;
  spring period `√(0.5/200) = 0.05`; Taylor's energy `1.25 · 140⁵ / 0.025² ≈ 25.7` kt;
  Planck length squared; Rayleigh's `(700/450)⁴ ≈ 5.86`; Reynolds number of the football;
  Jupiter's `5.203³` between `11.86²` and `11.88²`.

**Experimental axiom**: the sidereal year, `365.25636 d`, with a bar of ±0.05 d that is **ours**
(far wider than the measurement uncertainty; it absorbs the neglected Earth mass and the
difference between Earth's semi-major axis and 1 au). The theorem `year_within_error_bar` proves
that `2π √(a³/GM_⊙)` with `a = 1 au` (exact IAU value) and the IAU value of `GM_⊙` falls inside it.
The constant `2π` comes from Newtonian mechanics, not from dimensional analysis, as the article says.
Not checked: the drag coefficient 0.47 (an approximate measured value quoted in the text) and
Taylor's illustrative radius and time (round numbers, not a measurement claim).
-/

namespace WikiPhysics.DimensionalAnalysis

open Real

noncomputable section

/-! ## Rayleigh's method: unique exponents -/

/-- pendulum: `T = C l^a m^b g^c`; M: `b = 0`, L: `a + c = 0`, T: `−2c = 1` -/
theorem pendulum_exponents (a b c : ℝ) (hM : b = 0) (hL : a + c = 0) (hT : -2 * c = 1) :
    a = 1 / 2 ∧ b = 0 ∧ c = -1 / 2 := by
  refine ⟨by linarith, hM, by linarith⟩

/-- Kepler: `T = C a^α (GM)^β`; L: `α + 3β = 0`, T: `−2β = 1` -/
theorem kepler_exponents (α β : ℝ) (hL : α + 3 * β = 0) (hT : -2 * β = 1) :
    α = 3 / 2 ∧ β = -1 / 2 := by
  refine ⟨by linarith, by linarith⟩

/-- Taylor: `R = C E^a ρ^b t^c`; M: `a + b = 0`, L: `2a − 3b = 1`, T: `−2a + c = 0` -/
theorem taylor_exponents (a b c : ℝ) (hM : a + b = 0) (hL : 2 * a - 3 * b = 1)
    (hT : -2 * a + c = 0) : a = 1 / 5 ∧ b = -1 / 5 ∧ c = 2 / 5 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Planck length: `ħ^a G^b c^d`; M: `a − b = 0`, L: `2a + 3b + d = 1`, T: `−a − 2b − d = 0` -/
theorem planck_exponents (a b d : ℝ) (hM : a - b = 0) (hL : 2 * a + 3 * b + d = 1)
    (hT : -a - 2 * b - d = 0) : a = 1 / 2 ∧ b = 1 / 2 ∧ d = -3 / 2 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Buckingham π: drag on a sphere -/

/-- the columns of `ρ = (1,−3,0)`, `v = (0,1,−1)`, `D = (0,1,0)` (rows M, L, T) are independent -/
theorem repeating_vars_independent :
    Matrix.det !![(1 : ℝ), 0, 0; -3, 1, 1; 0, -1, 0] = 1 := by
  rw [Matrix.det_fin_three]
  simp [Matrix.vecHead, Matrix.vecTail]

/-- exponent vector of a product `F^f ρ^r v^w D^d μ^m`, rows M, L, T -/
def dimM (f r w d m : ℝ) : ℝ := f + r + m
def dimL (f r w d m : ℝ) : ℝ := f - 3 * r + w + d - m
def dimT (f r w d m : ℝ) : ℝ := -2 * f - w - m

/-- `F / (ρ v² D²)` is dimensionless -/
theorem pi1_dimensionless : dimM 1 (-1) (-2) (-2) 0 = 0 ∧ dimL 1 (-1) (-2) (-2) 0 = 0 ∧
    dimT 1 (-1) (-2) (-2) 0 = 0 := by
  unfold dimM dimL dimT; norm_num

/-- `μ / (ρ v D)` (inverse Reynolds number) is dimensionless -/
theorem pi2_dimensionless : dimM 0 (-1) (-1) (-1) 1 = 0 ∧ dimL 0 (-1) (-1) (-1) 1 = 0 ∧
    dimT 0 (-1) (-1) (-1) 1 = 0 := by
  unfold dimM dimL dimT; norm_num

/-- Stokes regime: without ρ, `F/(μ v D)` is dimensionless -/
theorem stokes_group : dimM 1 0 (-1) (-1) (-1) = 0 ∧ dimL 1 0 (-1) (-1) (-1) = 0 ∧
    dimT 1 0 (-1) (-1) (-1) = 0 := by
  unfold dimM dimL dimT; norm_num

theorem football_reynolds : (1.2 : ℝ) * 10 * 0.22 / 1.8e-5 = 146666 + 2 / 3 := by norm_num

/-! ## Numbers -/

theorem kmh_to_ms : (60 : ℝ) * 1000 / 3600 = 50 / 3 := by norm_num

theorem pendulum_period : 2.00 < 2 * π * Real.sqrt (1 / 9.81) ∧ 2 * π * Real.sqrt (1 / 9.81) < 2.01 := by
  have l : Real.sqrt ((0.3192 : ℝ) ^ 2) < Real.sqrt (1 / 9.81) :=
    Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have u : Real.sqrt (1 / 9.81) < Real.sqrt ((0.3194 : ℝ) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at l u
  have hp1 := Real.pi_gt_d4; have hp2 := Real.pi_lt_d4
  have m1 := mul_lt_mul'' hp1 l (by norm_num) (by norm_num)
  have m2 := mul_lt_mul'' hp2 u Real.pi_pos.le (Real.sqrt_nonneg _)
  constructor <;> nlinarith

theorem spring_period : Real.sqrt (0.5 / 200) = (0.05 : ℝ) := by
  rw [show (0.5 : ℝ) / 200 = 0.05 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

/-- Taylor's energy for `R = 140 m`, `t = 25 ms`, `ρ = 1.25 kg/m³`, in kilotons of TNT -/
theorem taylor_energy : 25 < (1.25 : ℝ) * 140 ^ 5 / 0.025 ^ 2 / 4.184e12 ∧
    (1.25 : ℝ) * 140 ^ 5 / 0.025 ^ 2 / 4.184e12 < 26 := by
  constructor <;> norm_num

/-- `ħ G / c³` (with ħ rounded to 1.054571817e-34 J s and G = 6.6743e-11) -/
theorem planck_length_sq : (1.615e-35 : ℝ) ^ 2 < 1.054571817e-34 * 6.6743e-11 / c ^ 3 ∧
    1.054571817e-34 * 6.6743e-11 / c ^ 3 < (1.617e-35 : ℝ) ^ 2 := by
  unfold c; constructor <;> norm_num

theorem rayleigh_blue : 5.85 < ((700 : ℝ) / 450) ^ 4 ∧ ((700 : ℝ) / 450) ^ 4 < 5.86 := by
  constructor <;> norm_num

theorem jupiter : (11.86 : ℝ) ^ 2 < 5.203 ^ 3 ∧ (5.203 : ℝ) ^ 3 < 11.88 ^ 2 := by
  constructor <;> norm_num

/-! ## Kepler's third law against the sidereal year -/

/-- one astronomical unit (exact, IAU 2012), m -/
def au : ℝ := 1.495978707e11
/-- heliocentric gravitational constant (IAU), m³/s² -/
def GMsun : ℝ := 1.32712440018e20

def X : ℝ := au ^ 3 / GMsun
/-- `2π √(a³/GM)` in days -/
def yearTheory : ℝ := 2 * π * Real.sqrt X / 86400

axiom year_meas : ℝ
/-- sidereal year in days; the ±0.05 d bar is ours -/
axiom year_meas_bar : (pm 365.25636 0.05).mem year_meas

theorem X_bounds : (5.0226e6 : ℝ) ^ 2 < X ∧ X < (5.0227e6 : ℝ) ^ 2 := by
  unfold X au GMsun; constructor <;> norm_num

theorem year_within_error_bar : (pm 365.25636 0.05).mem yearTheory := by
  obtain ⟨h1, h2⟩ := X_bounds
  have l : Real.sqrt ((5.0226e6 : ℝ) ^ 2) < Real.sqrt X := Real.sqrt_lt_sqrt (by positivity) h1
  have u : Real.sqrt X < Real.sqrt ((5.0227e6 : ℝ) ^ 2) :=
    Real.sqrt_lt_sqrt (by linarith [sq_nonneg (5.0226e6 : ℝ)]) h2
  rw [Real.sqrt_sq (by norm_num)] at l u
  have hp1 := Real.pi_gt_d4; have hp2 := Real.pi_lt_d4
  have m1 := mul_lt_mul'' hp1 l (by norm_num) (by norm_num)
  have m2 := mul_lt_mul'' hp2 u Real.pi_pos.le (Real.sqrt_nonneg _)
  show (365.25636 : ℝ) - 0.05 ≤ yearTheory ∧ yearTheory ≤ 365.25636 + 0.05
  unfold yearTheory
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

end

end WikiPhysics.DimensionalAnalysis
