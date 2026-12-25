import WikiPhysics.Basic

/-!
# Bogomol'nyi–Prasad–Sommerfield bound (חסם בוגומולני–פרסאד–זומרפילד)

The BPS bound is a theoretical statement; no BPS state has been observed, so
there is no `within_error_bar` theorem.  The one comparison with measured
values is an *exclusion*: with CODATA values of `m_e`, `G` and `ε₀` (axioms
with bars; `e` exact), the electron's charge-to-mass ratio in geometric units
exceeds `2·10²¹`, so the electron is very far from saturating the
extremality (BPS) bound `M ≥ |Q|` of charged black holes
(`electron_far_from_extremal`).

Exact checks:
* kink: `E(a) = (2/3)v²a + 2s²v⁴/(3a) ≥ (4/3) s v³` (`s = √(λ/2)`), with
  equality exactly at the Bogomolny solution `a = s v`;
* the Bogomolny completion `½B² + ½D² = ½(B − D)² + B·D`;
* the Prasad–Sommerfield profiles `K = ξ/sinh ξ`, `H = ξ coth ξ − 1` satisfy
  the radial Bogomolny equations `ξK' = −KH`, `ξH' = H + 1 − K²`
  (written with the explicit derivatives);
* dyon: `g cos α + q sin α ≤ √(g² + q²)`, and `√(g² + q²) < |g| + |q|`
  (stability against decay into monopole + charged particle);
* monopole mass `4πv/e = M_W/α` with `M_W = ev`, `α = e²/4π`;
* the algebraic core of the SUSY bound: `2(M − |Z|) = ‖a†ψ‖² + ‖aψ‖² ⇒ M ≥ |Z|`;
* Reissner–Nordström: a real horizon `r² − 2Mr + Q² = 0` forces `M² ≥ Q²`.
-/

namespace WikiPhysics.BPSBound

open WikiPhysics

/-- Kink energy of the trial profile versus the BPS bound. -/
theorem kink_bound (a v s : ℝ) (ha : 0 < a) :
    (4/3) * s * v ^ 3 ≤ (2/3) * v ^ 2 * a + 2 * s ^ 2 * v ^ 4 / (3 * a) := by
  have key : (2/3) * v ^ 2 * a + 2 * s ^ 2 * v ^ 4 / (3 * a) - (4/3) * s * v ^ 3
      = 2 * v ^ 2 * (a - s * v) ^ 2 / (3 * a) := by
    field_simp; ring
  have : 0 ≤ 2 * v ^ 2 * (a - s * v) ^ 2 / (3 * a) := by positivity
  linarith

theorem kink_saturated (v s : ℝ) (hsv : 0 < s * v) :
    (2/3) * v ^ 2 * (s * v) + 2 * s ^ 2 * v ^ 4 / (3 * (s * v)) = (4/3) * s * v ^ 3 := by
  field_simp; ring

/-- Bogomolny completion (pointwise). -/
theorem completion (B D : ℝ) : B ^ 2 / 2 + D ^ 2 / 2 = (B - D) ^ 2 / 2 + B * D := by ring

/-- Prasad–Sommerfield: `ξ K' = −K H` with `K = ξ/sinh ξ`, `K' = (sinh ξ − ξ cosh ξ)/sinh² ξ`,
`H = ξ cosh ξ / sinh ξ − 1`. -/
theorem ps_K (ξ : ℝ) (h : Real.sinh ξ ≠ 0) :
    ξ * ((Real.sinh ξ - ξ * Real.cosh ξ) / Real.sinh ξ ^ 2)
      = -(ξ / Real.sinh ξ) * (ξ * Real.cosh ξ / Real.sinh ξ - 1) := by
  field_simp; ring

/-- Prasad–Sommerfield: `ξ H' = H + 1 − K²` with `H' = cosh/sinh − ξ/sinh²`. -/
theorem ps_H (ξ : ℝ) (h : Real.sinh ξ ≠ 0) :
    ξ * (Real.cosh ξ / Real.sinh ξ - ξ / Real.sinh ξ ^ 2)
      = (ξ * Real.cosh ξ / Real.sinh ξ - 1) + 1 - (ξ / Real.sinh ξ) ^ 2 := by
  field_simp; ring

/-- Dyon: the strongest bound over the angle α. -/
theorem dyon_cauchy_schwarz (g q c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    g * c + q * s ≤ Real.sqrt (g ^ 2 + q ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (g * s - q * c)]

/-- Dyon stability: `√(g² + q²) < |g| + |q|` when both charges are nonzero. -/
theorem dyon_stable (g q : ℝ) (hg : g ≠ 0) (hq : q ≠ 0) :
    Real.sqrt (g ^ 2 + q ^ 2) < |g| + |q| := by
  rw [Real.sqrt_lt' (by positivity)]
  have h1 : 0 < |g| := abs_pos.mpr hg
  have h2 : 0 < |q| := abs_pos.mpr hq
  have : (|g| + |q|) ^ 2 = g ^ 2 + q ^ 2 + 2 * |g| * |q| := by
    rw [add_sq, sq_abs, sq_abs]; ring
  rw [this]; nlinarith [mul_pos h1 h2]

/-- Monopole mass: `4πv/e = (e v)/(e²/4π)`. -/
theorem monopole_mass (v e : ℝ) (he : e ≠ 0) :
    4 * Real.pi * v / e = (e * v) / (e ^ 2 / (4 * Real.pi)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Algebraic core of the SUSY bound. -/
theorem susy_bound (M Z x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 2 * (M - Z) = x + y) :
    Z ≤ M := by linarith

/-- Reissner–Nordström: a real horizon requires `M² ≥ Q²`. -/
theorem rn_horizon (M Q r : ℝ) (h : r ^ 2 - 2 * M * r + Q ^ 2 = 0) : Q ^ 2 ≤ M ^ 2 := by
  nlinarith [sq_nonneg (r - M)]

/-! ## Exclusion: the electron is not near-extremal -/

def G_bar : Bar := ⟨6.67415e-11, 6.67445e-11⟩
def eps0_bar : Bar := pm 8.8541878188e-12 1.4e-21
axiom Gn : ℝ
axiom Gn_in : G_bar.mem Gn
axiom eps0 : ℝ
axiom eps0_in : eps0_bar.mem eps0

/-- `(e/m_e)² / (4π ε₀ G) > 4·10⁴²`, i.e. `Q/M > 2·10²¹` in geometric units. -/
theorem electron_far_from_extremal : (4e42:ℝ) < (e / m_e) ^ 2 / (4 * Real.pi * eps0 * Gn) := by
  obtain ⟨g1, g2⟩ := Gn_in; obtain ⟨p1, p2⟩ := eps0_in
  simp only [G_bar, eps0_bar, pm] at g1 g2 p1 p2
  obtain ⟨m1, m2⟩ := m_e_bar
  have hpi := Real.pi_lt_d2
  have hpp := Real.pi_pos
  have hm : 0 < m_e := by linarith
  have hd : 0 < 4 * Real.pi * eps0 * Gn := by
    have : 0 < eps0 := by linarith
    have : 0 < Gn := by linarith
    positivity
  rw [lt_div_iff₀ hd, div_pow]
  rw [lt_div_iff₀ (by positivity)]
  have hden : 4 * Real.pi * eps0 * Gn < 4 * 3.15 * 8.8541878202e-12 * 6.67445e-11 := by
    have h1 : Real.pi * eps0 < 3.15 * 8.8541878202e-12 := by nlinarith
    have h2 : Real.pi * eps0 * Gn < 3.15 * 8.8541878202e-12 * 6.67445e-11 := by nlinarith
    nlinarith
  have hm2 : m_e ^ 2 ≤ (9.1093837167e-31:ℝ) ^ 2 := by nlinarith
  unfold e
  nlinarith [mul_le_mul hm2 hden.le (by positivity) (by positivity)]

end WikiPhysics.BPSBound
