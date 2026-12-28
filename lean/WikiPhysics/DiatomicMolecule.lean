import WikiPhysics.Basic

/-!
# Diatomic molecule — מולקולה דו-אטומית

* `inertia_two_body`: with m₁ r₁ = m₂ r₂ and r₁ + r₂ = r the moment of inertia m₁r₁² + m₂r₂² equals (m₁m₂/(m₁+m₂)) r².
* `rotational_gap`: F(J+1) − F(J) = 2B(J+1); `branches`: positions of the R and P lines; `morse_curvature`: k = 2 D a².
* `morse_anharmonic`: the fundamental line of the Morse levels is ω − 2ωx; `bond_orders`: electron counts.

**Experimental axiom**: the difference between the dissociation energies of D₂ and H₂, 630.3 ± 5 cm⁻¹; the measured value is known far better and the bar is
OURS (it allows for the neglected higher terms). `zero_point_shift_within_error_bar`: the zero-point energies computed from the H₂ constants
(4401.2 and 121.3 cm⁻¹) and the reduced-mass ratio 0.50038 fall in the bar. `no_zero_point_excluded`: a difference of 0 does not.

**Not checked:** molecular-orbital theory, the table of bond energies, the figure.
-/

namespace WikiPhysics.DiatomicMolecule

noncomputable section

theorem inertia_two_body (m1 m2 r1 r2 r : ℝ) (h : m1 + m2 ≠ 0) (hb : m1 * r1 = m2 * r2) (hr : r1 + r2 = r) :
    m1 * r1 ^ 2 + m2 * r2 ^ 2 = m1 * m2 / (m1 + m2) * r ^ 2 := by
  rw [div_mul_eq_mul_div, eq_div_iff h, ← hr]
  linear_combination (m1 * r1 - m2 * r2) * hb

theorem rotational_gap (B J : ℝ) : B * ((J + 1) * (J + 2)) - B * (J * (J + 1)) = 2 * B * (J + 1) := by ring

theorem branches (v B J : ℝ) : v + B * ((J + 1) * (J + 2)) - B * (J * (J + 1)) = v + 2 * B * (J + 1) ∧
    v + B * ((J - 1) * J) - B * (J * (J + 1)) = v - 2 * B * J := by constructor <;> ring

theorem morse_anharmonic (w x : ℝ) : (w * (3 / 2) - x * (3 / 2) ^ 2) - (w * (1 / 2) - x * (1 / 2) ^ 2) = w - 2 * x := by ring

/-- the derivative of the Morse force 2 D a (1 − e^{−a s}) e^{−a s} at the minimum is k = 2 D a² -/
theorem morse_curvature (D a : ℝ) :
    HasDerivAt (fun s : ℝ => 2 * D * a * ((1 - Real.exp (-(a * s))) * Real.exp (-(a * s)))) (2 * D * a ^ 2) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => -(a * s)) (-a) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).neg
  have h2 := h1.exp
  have h3 := ((h2.const_sub 1).mul h2).const_mul (2 * D * a)
  convert h3 using 1
  simp
  ring

/-- (bonding − antibonding)/2 for the valence shell: N₂, O₂, F₂, Ne₂ -/
theorem bond_orders : (8 - 2) / 2 = (3 : ℚ) ∧ (8 - 4) / 2 = (2 : ℚ) ∧ (8 - 6) / 2 = (1 : ℚ) ∧ (8 - 8) / 2 = (0 : ℚ) := by norm_num

axiom dD : ℝ
/-- cm⁻¹; our bar -/
axiom dD_bar : (pm 630.3 5).mem dD

/-- zero-point energy difference; ρ² is the ratio of the reduced masses of H₂ and D₂ -/
def zeroPointShift (ρ : ℝ) : ℝ := (4401.2 / 2 - 121.3 / 4) - (4401.2 * ρ / 2 - 121.3 * ρ ^ 2 / 4)

theorem zero_point_shift_within_error_bar : (pm 630.3 5).mem (zeroPointShift (Real.sqrt 0.50038)) := by
  have a : (0.7073 : ℝ) < Real.sqrt 0.50038 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : Real.sqrt 0.50038 < (0.7074 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s : Real.sqrt 0.50038 ^ 2 = 0.50038 := Real.sq_sqrt (by norm_num)
  unfold zeroPointShift
  rw [s]
  constructor
  · show (630.3 - 5 : ℝ) ≤ _
    linarith
  · show _ ≤ (630.3 + 5 : ℝ)
    linarith

theorem no_zero_point_excluded : 0 < dD := by
  obtain ⟨a, _⟩ := dD_bar
  exact lt_of_lt_of_le (by norm_num) a

end

end WikiPhysics.DiatomicMolecule
