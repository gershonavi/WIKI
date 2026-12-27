import Mathlib

/-!
# Integrable system — מערכת אינטגרבילית

Checks of the algebra and worked numbers in the article.

* `central_potential_Lz`: for V(x² + y²), with ∂V/∂x = 2xV' and ∂V/∂y = 2yV', the potential part of
  {L_z, H} is x·∂V/∂y − y·∂V/∂x = 0; `kinetic_Lz`: the kinetic part (p_y·p_x − p_x·p_y)/m vanishes too.
* `lax_oscillator`: for L = [[p, ωq], [ωq, −p]] and B = (ω/2)[[0, −1], [1, 0]], the entries of
  [B, L] = BL − LB are (−ω²q, ωp; ωp, ω²q), so L̇ = [B, L] is q̇ = p, ṗ = −ω²q.
* `lax_trace`: tr L² = 2(p² + ω²q²) = 4H (m = 1), and d/dt tr L² = 4(p ṗ + ω² q q̇) = 0 on the flow.
* `trace_commutator`: tr(BL − LB) = 0 for any 2×2 matrices (the reason tr Lᵏ is conserved).
* `oscillator_action`: the orbit ellipse has semi-axes √(2E/(mω²)) and √(2mE), whose product is 2E/ω,
  so I = (area)/(2π) = E/ω; for E = 8 J, ω = 2 s⁻¹: I = 4 J·s.
* `golden`: φ = (1 + √5)/2 satisfies φ² = φ + 1, and 1.618 < φ < 1.6181.
* `soliton_mass`: the KdV soliton −(c/2)sech²(√c(x − ct)/2) has ∫u dx = −(c/2)·(4/√c) = −2√c; for c = 4
  this is −4, and the amplitude is −2.
* `liouville_count`: in a 2n-dimensional phase space, n integrals leave an n-dimensional torus.

Pure mathematics: there is no experimental axiom.
-/

namespace WikiPhysics.IntegrableSystem

noncomputable section

theorem central_potential_Lz (x y V' : ℝ) : x * (2 * y * V') - y * (2 * x * V') = 0 := by ring

theorem kinetic_Lz (px py m : ℝ) : (py * px - px * py) / m = 0 := by ring

theorem lax_oscillator (p q ω : ℝ) :
    (0 * p + (-ω / 2) * (ω * q)) - (p * 0 + (ω * q) * (ω / 2)) = -ω ^ 2 * q ∧
      (0 * (ω * q) + (-ω / 2) * (-p)) - (p * (-ω / 2) + (ω * q) * 0) = ω * p ∧
      ((ω / 2) * p + 0 * (ω * q)) - ((ω * q) * 0 + (-p) * (ω / 2)) = ω * p ∧
      ((ω / 2) * (ω * q) + 0 * (-p)) - ((ω * q) * (-ω / 2) + (-p) * 0) = ω ^ 2 * q := by
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem lax_trace (p q ω pdot qdot : ℝ) (hq : qdot = p) (hp : pdot = -ω ^ 2 * q) :
    p * p + (ω * q) * (ω * q) + (ω * q) * (ω * q) + (-p) * (-p) = 2 * (p ^ 2 + ω ^ 2 * q ^ 2) ∧
      4 * (p * pdot + ω ^ 2 * q * qdot) = 0 := by
  constructor
  · ring
  · rw [hq, hp]; ring

theorem trace_commutator (b11 b12 b21 b22 l11 l12 l21 l22 : ℝ) :
    ((b11 * l11 + b12 * l21) - (l11 * b11 + l12 * b21)) +
      ((b21 * l12 + b22 * l22) - (l21 * b12 + l22 * b22)) = 0 := by ring

theorem oscillator_action (E m ω : ℝ) (hE : 0 ≤ E) (hm : 0 < m) (hω : 0 < ω) :
    Real.sqrt (2 * E / (m * ω ^ 2)) * Real.sqrt (2 * m * E) = 2 * E / ω := by
  rw [← Real.sqrt_mul (by positivity)]
  have h : 2 * E / (m * ω ^ 2) * (2 * m * E) = (2 * E / ω) ^ 2 := by
    have hm0 : m ≠ 0 := hm.ne'
    have hω0 : ω ≠ 0 := hω.ne'
    first | (field_simp; ring) | field_simp
  rw [h, Real.sqrt_sq (by positivity)]

theorem oscillator_action_example : (2 * (8 : ℝ) / 2) / 2 = 4 := by norm_num

theorem golden :
    ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 ∧
      (1.618 : ℝ) < (1 + Real.sqrt 5) / 2 ∧ (1 + Real.sqrt 5) / 2 < 1.6181 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s1 : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 5 < 2.2362 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, by linarith, by linarith⟩
  nlinarith [h5]

theorem soliton_mass : -(4 / 2) * (4 / Real.sqrt 4) = (-4 : ℝ) ∧ -(4 : ℝ) / 2 = -2 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]; constructor <;> norm_num

theorem soliton_mass_general (c : ℝ) (hc : 0 < c) : -(c / 2) * (4 / Real.sqrt c) = -2 * Real.sqrt c := by
  rw [show -(c / 2) * (4 / Real.sqrt c) = -2 * (c / Real.sqrt c) by ring, Real.div_sqrt]

theorem liouville_count (n : ℕ) : 2 * n - n = n := by omega

end

end WikiPhysics.IntegrableSystem
