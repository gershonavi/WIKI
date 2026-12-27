import WikiPhysics.Basic

/-!
# Second-harmonic generation — יצירת הרמוניה שנייה

Checks of the derivations and worked numbers in the article.

* `square_doubles`: cos²(ωt) = 1/2 + cos(2ωt)/2 — a quadratic response has a DC part and a 2ω part.
* `inversion_forbids`: if P = χE² and the medium is centrosymmetric (P(−E) = −P(E) for every E),
  then χ = 0.
* `sech_tanh_conservation`: (A/cosh x)² + (A tanh x)² = A², energy conservation of the depleted solution.
* `tanh_deriv`: d/dx (sinh x / cosh x) = 1/cosh² x; with it, A₂ = A tanh(κAz) satisfies dA₂/dz = κA₁²
  for A₁ = A sech(κAz).
* `undepleted_limit`: the undepleted efficiency (L/l)² with 1/l² = ω²d²|A|²/(n²c²) and
  |A|² = 2I/(nε₀c) equals 2ω²d²L²I/(n³ε₀c³).
* `atomic_field`: e/(4πε₀a₀²) is between 5.14·10¹¹ and 5.15·10¹¹ V/m, so χ⁽²⁾ ~ 1/E_at ≈ 1.94 pm/V.
* `ktp_efficiency`: 8π²d²L²/(n³ε₀cλ²) for d = 3 pm/V, L = 1 cm, n = 1.8, λ = 1064 nm is between
  4.05·10⁻¹² and 4.06·10⁻¹² m²/W; at 10⁹ W/m² the efficiency is 0.405–0.406 %.
* `qpm`: the poling period λ/(2Δn) = 1.064 µm/(2·0.078) is between 6.82 and 6.83 µm, and the
  first-order penalty (2/π)² is between 0.405 and 0.406.
* `ruby`: 694.3 nm / 2 = 347.15 nm.

No experimental axiom: d_eff(KTP) = 3 pm/V and the indices of LiNbO₃ are approximate nominal values;
the Bohr radius and ε₀ are written as definitions with their CODATA 2018 digits.
-/

namespace WikiPhysics.SecondHarmonicGeneration

noncomputable section

open Real

theorem square_doubles (x : ℝ) : Real.cos x ^ 2 = 1 / 2 + Real.cos (2 * x) / 2 := by
  rw [Real.cos_sq x]

theorem inversion_forbids (χ : ℝ) (h : ∀ E : ℝ, χ * (-E) ^ 2 = -(χ * E ^ 2)) : χ = 0 := by
  have h1 := h 1
  norm_num at h1
  linarith

theorem sech_tanh_conservation (A x : ℝ) :
    (A / Real.cosh x) ^ 2 + (A * (Real.sinh x / Real.cosh x)) ^ 2 = A ^ 2 := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h2' : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by rw [Real.cosh_sq x]; ring
  have key : 1 / Real.cosh x ^ 2 + Real.sinh x ^ 2 / Real.cosh x ^ 2 = 1 := by
    rw [div_add_div_same, h2']; exact div_self (pow_ne_zero 2 hc)
  calc (A / Real.cosh x) ^ 2 + (A * (Real.sinh x / Real.cosh x)) ^ 2
      = A ^ 2 * (1 / Real.cosh x ^ 2 + Real.sinh x ^ 2 / Real.cosh x ^ 2) := by ring
    _ = A ^ 2 := by rw [key, mul_one]

theorem tanh_deriv (x : ℝ) :
    HasDerivAt (fun y => Real.sinh y / Real.cosh y) (1 / Real.cosh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  convert h using 1
  have h2 := Real.cosh_sq x
  congr 1
  nlinarith [h2]

theorem undepleted_limit (ω d L I n ε c : ℝ) (hn : n ≠ 0) (hε : ε ≠ 0) (hc : c ≠ 0) :
    ω ^ 2 * d ^ 2 * (2 * I / (n * ε * c)) / (n ^ 2 * c ^ 2) * L ^ 2 =
      2 * ω ^ 2 * d ^ 2 * L ^ 2 * I / (n ^ 3 * ε * c ^ 3) := by
  first | (field_simp; ring) | field_simp

def eps0 : ℝ := 8.8541878128e-12
def a0 : ℝ := 5.29177210903e-11

theorem atomic_field :
    (5.14e11 : ℝ) < e / (4 * π * eps0 * a0 ^ 2) ∧ e / (4 * π * eps0 * a0 ^ 2) < 5.15e11 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hd : (0 : ℝ) < 4 * π * eps0 * a0 ^ 2 := by unfold eps0 a0; positivity
  constructor
  · rw [lt_div_iff₀ hd]; unfold eps0 a0 e; nlinarith
  · rw [div_lt_iff₀ hd]; unfold eps0 a0 e; nlinarith

theorem ktp_efficiency :
    (4.05e-12 : ℝ) < 8 * π ^ 2 * (3e-12) ^ 2 * (1e-2) ^ 2 / (1.8 ^ 3 * eps0 * c * (1064e-9) ^ 2) ∧
      8 * π ^ 2 * (3e-12) ^ 2 * (1e-2) ^ 2 / (1.8 ^ 3 * eps0 * c * (1064e-9) ^ 2) < 4.06e-12 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have q2 : π ^ 2 < (9.8697 : ℝ) := by nlinarith
  have hd : (0 : ℝ) < 1.8 ^ 3 * eps0 * c * (1064e-9) ^ 2 := by unfold eps0 c; norm_num
  constructor
  · rw [lt_div_iff₀ hd]; unfold eps0 c; nlinarith
  · rw [div_lt_iff₀ hd]; unfold eps0 c; nlinarith

theorem qpm :
    (6.82 : ℝ) < 1.064 / (2 * 0.078) ∧ 1.064 / (2 * 0.078) < (6.83 : ℝ) ∧
      (0.405 : ℝ) < (2 / π) ^ 2 ∧ (2 / π) ^ 2 < 0.406 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < π ^ 2 := by positivity
  have q1 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have q2 : π ^ 2 < (9.8697 : ℝ) := by nlinarith
  have e1 : (2 / π) ^ 2 = 4 / π ^ 2 := by
    have : π ≠ 0 := Real.pi_ne_zero
    first | (field_simp; ring) | field_simp | ring
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [e1, lt_div_iff₀ hp]; nlinarith
  · rw [e1, div_lt_iff₀ hp]; nlinarith

theorem ruby : (694.3 : ℝ) / 2 = 347.15 := by norm_num

end

end WikiPhysics.SecondHarmonicGeneration
