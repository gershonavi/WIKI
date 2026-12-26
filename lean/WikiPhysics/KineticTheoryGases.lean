import WikiPhysics.Basic

/-!
# Kinetic theory of gases (תורת הגזים הקינטית)

Checks of the worked examples of the article (exact `k_B`, `N_A`; atomic mass unit
`1.66053906660 × 10⁻²⁷ kg` and molar masses are our quoted inputs).

* **Pressure from wall collisions**: momentum `2mvₓ` per collision times the flux `n vₓ/2`
  gives `n m vₓ²`; with isotropy `⟨vₓ²⟩ = ⟨v²⟩/3` this is `P = n m ⟨v²⟩/3` (symbolic).
* **Temperature**: `P = n k_B T` and `P = n m ⟨v²⟩/3` give `½ m ⟨v²⟩ = (3/2) k_B T` (symbolic).
* **Loschmidt number** `P/(k_B T)` at 101325 Pa and 273.15 K: between `2.686 × 10²⁵` and
  `2.687 × 10²⁵ m⁻³`.
* **rms speed of N₂ at 300 K**: `√(3k_BT/m)` between 516 and 517 m/s.
* **Equipartition**: `(3/2)R` between 12.47 and 12.48 J/(mol K), `(5/2)R` between 20.78 and
  20.79.

**Experimental axiom**: the speed of sound in argon at 273.16 K (zero-pressure limit),
`307.8 m/s`, with a bar `± 0.1 m/s` that is *ours* (value quoted from memory of acoustic
gas-thermometry work). The kinetic-theory prediction for a monatomic gas, `√((5/3) R T/M)` with
`M = 0.039948 kg/mol`, lies in the bar (`argon_sound_within_error_bar`); the diatomic value
`γ = 7/5` lies outside.
-/

namespace WikiPhysics.KineticTheoryGases

open WikiPhysics

theorem wall_pressure (n m vx v2 : ℝ) (hiso : vx ^ 2 = v2 / 3) :
    (2 * m * vx) * (n * vx / 2) = n * m * v2 / 3 := by
  have : (2 * m * vx) * (n * vx / 2) = n * m * vx ^ 2 := by ring
  rw [this, hiso]; ring

theorem temperature_energy (n m v2 T : ℝ) (hn : n ≠ 0) (h : n * kB * T = n * m * v2 / 3) :
    m * v2 / 2 = 3 / 2 * (kB * T) := by
  have h2 : kB * T = m * v2 / 3 := by
    have := mul_left_cancel₀ hn (show n * (kB * T) = n * (m * v2 / 3) by linear_combination h)
    exact this
  rw [h2]; ring

theorem loschmidt : 2.686e25 < 101325 / (kB * 273.15) ∧ 101325 / (kB * 273.15) < 2.687e25 := by
  unfold kB; constructor <;> norm_num

theorem rms_nitrogen : 516 < Real.sqrt (3 * kB * 300 / (28.0134 * 1.66053906660e-27)) ∧
    Real.sqrt (3 * kB * 300 / (28.0134 * 1.66053906660e-27)) < 517 := by
  unfold kB
  constructor
  · rw [show (516 : ℝ) = Real.sqrt (516 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (517 : ℝ) = Real.sqrt (517 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

theorem equipartition : 12.47 < 3 / 2 * R ∧ 3 / 2 * R < 12.48 ∧ 20.78 < 5 / 2 * R ∧ 5 / 2 * R < 20.79 := by
  unfold R kB NA; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

noncomputable def cArgon (γ : ℝ) : ℝ := Real.sqrt (γ * R * 273.16 / 0.039948)

axiom soundArgon : ℝ
/-- `307.8 ± 0.1 m/s` (our bar). -/
axiom soundArgon_bar : (pm 307.8 0.1).mem soundArgon

theorem argon_sound_within_error_bar : (pm 307.8 0.1).mem (cArgon (5 / 3)) := by
  unfold cArgon pm Bar.mem R kB NA
  constructor
  · rw [show (307.8 - 0.1 : ℝ) = Real.sqrt ((307.8 - 0.1) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [show (307.8 + 0.1 : ℝ) = Real.sqrt ((307.8 + 0.1) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)

theorem diatomic_outside_error_bar : ¬ (pm 307.8 0.1).mem (cArgon (7 / 5)) := by
  unfold cArgon pm Bar.mem R kB NA
  intro ⟨h1, _⟩
  have : Real.sqrt (7 / 5 * (1.380649e-23 * 6.02214076e23) * 273.16 / 0.039948) < 300 := by
    rw [show (300 : ℝ) = Real.sqrt (300 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  linarith

end WikiPhysics.KineticTheoryGases
