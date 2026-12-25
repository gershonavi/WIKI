import WikiPhysics.Basic

/-!
# Bottomness (תחתיות)

Experimental input (axiom), PDG: the B⁰ lifetime `τ(B⁰) = 1.517 ± 0.004 ps`.

Checks:
* exact: the generalised Gell-Mann–Nishijima formula `Q = I₃ + (𝓑 + S + C + B' + T)/2`
  gives the right charge for the b quark and for B⁺, B⁰, B_s⁰, B_c⁺, Λ_b⁰, Ξ_b⁻, Ω_b⁻;
* `spectator_estimate`: the spectator-model lifetime
  `τ = ħ · 192π³ / (G_F² m_b⁵ |V_cb|² f N)` with `G_F = 1.1663788e-5 GeV⁻²`,
  `m_b = 4.8 GeV`, `|V_cb| = 0.0411`, `N = 9`, and the phase-space factor `f` taken
  as an input in `[0.53, 0.55]`, lies between 1.33 and 1.43 ps;
* `lifetime_within_error_bar`: the measured lifetime lies inside **our** ±20%
  model bar around the estimate (for every estimate in that range) — honest: the
  spectator model is crude, and the 20% is our assignment, not a computed error;
* `Upsilon4S_momentum`: the B momentum from Υ(4S) → BB̄, `p² = 10 × 10569.4`,
  lies between 325 and 326 MeV (squared bounds);
* `mixing_chi_d`: `χ_d = x²/(2(1 + x²))` with `x = 0.5065 × 1.517` lies between
  0.185 and 0.187.
-/

namespace WikiPhysics.Bottomness

open WikiPhysics

/-- Generalised Gell-Mann–Nishijima charge. -/
def Q (I3 Bn S C B' T : ℚ) : ℚ := I3 + (Bn + S + C + B' + T) / 2

theorem charges :
    Q 0 (1/3) 0 0 (-1) 0 = -1/3 ∧        -- b quark
    Q (1/2) 0 0 0 1 0 = 1 ∧             -- B⁺ = u b̄
    Q (-1/2) 0 0 0 1 0 = 0 ∧            -- B⁰ = d b̄
    Q 0 0 (-1) 0 1 0 = 0 ∧              -- B_s⁰ = s b̄
    Q 0 0 0 1 1 0 = 1 ∧                 -- B_c⁺ = c b̄
    Q 0 1 0 0 (-1) 0 = 0 ∧              -- Λ_b⁰ = udb
    Q (-1/2) 1 (-1) 0 (-1) 0 = -1 ∧     -- Ξ_b⁻ = dsb
    Q 0 1 (-2) 0 (-1) 0 = -1 := by      -- Ω_b⁻ = ssb
  unfold Q; norm_num

def tauB0_bar : Bar := pm 1.517 0.004
axiom tauB0 : ℝ
axiom tauB0_in : tauB0_bar.mem tauB0

/-- Spectator-model lifetime in ps. -/
noncomputable def tauSpec (f : ℝ) : ℝ :=
  6.582119569e-25 * (192 * Real.pi ^ 3) /
    ((1.1663788e-5) ^ 2 * 4.8 ^ 5 * 0.0411 ^ 2 * f * 9) * 1e12

theorem spectator_estimate (f : ℝ) (h1 : 0.53 ≤ f) (h2 : f ≤ 0.55) :
    1.33 < tauSpec f ∧ tauSpec f < 1.43 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hp3l : (3.14:ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have hp3u : Real.pi ^ 3 < (3.15:ℝ) ^ 3 := pow_lt_pow_left₀ p2 (by positivity) (by norm_num)
  have hd : 0 < (1.1663788e-5:ℝ) ^ 2 * 4.8 ^ 5 * 0.0411 ^ 2 * f * 9 := by positivity
  unfold tauSpec
  constructor
  · rw [show (1.33:ℝ) = 1.33e-12 * 1e12 by norm_num]
    apply mul_lt_mul_of_pos_right _ (by norm_num)
    rw [lt_div_iff₀ hd]; nlinarith
  · rw [show (1.43:ℝ) = 1.43e-12 * 1e12 by norm_num]
    apply mul_lt_mul_of_pos_right _ (by norm_num)
    rw [div_lt_iff₀ hd]; nlinarith

/-- Our ±20% model bar around a spectator estimate `t`. -/
def model_bar (t : ℝ) : Bar := ⟨0.8 * t, 1.2 * t⟩

theorem lifetime_within_error_bar (f : ℝ) (h1 : 0.53 ≤ f) (h2 : f ≤ 0.55) :
    (model_bar (tauSpec f)).mem tauB0 := by
  obtain ⟨a, b⟩ := spectator_estimate f h1 h2
  obtain ⟨c, d⟩ := tauB0_in
  simp only [model_bar, tauB0_bar, pm] at *
  constructor <;> linarith

theorem Upsilon4S_momentum :
    (325:ℝ) ^ 2 < (5289.7 ^ 2 - 5279.7 ^ 2) ∧ (5289.7 ^ 2 - 5279.7 ^ 2) < (326:ℝ) ^ 2 := by
  constructor <;> norm_num

theorem mixing_chi_d :
    (0.185:ℝ) < (0.5065 * 1.517) ^ 2 / (2 * (1 + (0.5065 * 1.517) ^ 2)) ∧
    (0.5065 * 1.517) ^ 2 / (2 * (1 + (0.5065 * 1.517) ^ 2)) < (0.187:ℝ) := by
  constructor <;> norm_num

end WikiPhysics.Bottomness
