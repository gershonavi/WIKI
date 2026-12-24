import WikiPhysics.Basic

/-!
# Belavkin equation — exact checks of the qubit and free-particle examples (no experiment)

This file contains **no experimental axiom**: it checks algebraic statements used in the article.

Qubit, L = √k σ_z. Write ρ = [[a, b], [c, d]].
* `lindblad_qubit`: the dissipator LρL† − ½(L†Lρ + ρL†L) has entries (0, −2kb; −2kc, 0): the
  populations do not change and the coherences decay at rate 2k.
* `collapse_probability`: if a martingale ⟨σ_z⟩ ends at +1 with probability p and at −1 otherwise,
  and starts at z₀, then p = (1 + z₀)/2 (Born rule from the filtering equation).
* `zeno_two`, `zeno_four`: with n equally spaced projective measurements during a π pulse the
  transition probability is (1 − cosⁿ(π/n))/2: 1/2 for n = 2 and 3/8 for n = 4.

Free particle, L = √k x̂, H = p̂²/2m. Gaussian posterior with variances V_x, V_p and covariance C.
* `steady_state_pure`: the steady state of the Riccati equations, C = 2mkV_x², V_p = 8m²k²V_x³,
  16 m²k² V_x⁴ = ħ², is a minimum-uncertainty state: V_x V_p − C² = ħ²/4.
-/

namespace WikiPhysics.BelavkinEquation

/-- Entries of k (σ_z ρ σ_z − ρ) for ρ = [[a,b],[c,d]] (σ_z = diag(1,−1), L†L = k·1). -/
def dissip (k a b c d : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (k * (a - a), k * (-b - b), k * (-c - c), k * (d - d))

theorem lindblad_qubit (k a b c d : ℝ) :
    dissip k a b c d = (0, -2 * k * b, -2 * k * c, 0) := by
  unfold dissip; ext <;> simp <;> ring

theorem collapse_probability (p z0 : ℝ) (h : p * 1 + (1 - p) * (-1) = z0) : p = (1 + z0) / 2 := by
  linarith

theorem zeno_two : (1 - Real.cos (Real.pi / 2) ^ 2) / 2 = 1 / 2 := by
  rw [Real.cos_pi_div_two]; norm_num

theorem zeno_four : (1 - Real.cos (Real.pi / 4) ^ 4) / 2 = 3 / 8 := by
  rw [Real.cos_pi_div_four]
  have h : (Real.sqrt 2 / 2) ^ 4 = 1 / 4 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have e : (Real.sqrt 2 / 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 / 16 := by ring
    rw [e, this]; norm_num
  rw [h]; norm_num

theorem steady_state_pure (m k V hbar : ℝ) (hV : 16 * m ^ 2 * k ^ 2 * V ^ 4 = hbar ^ 2) :
    V * (8 * m ^ 2 * k ^ 2 * V ^ 3) - (2 * m * k * V ^ 2) ^ 2 = hbar ^ 2 / 4 := by
  nlinarith [hV]

end WikiPhysics.BelavkinEquation
