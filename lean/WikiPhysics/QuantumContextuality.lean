import WikiPhysics.Basic

/-!
# Quantum contextuality (הקשריות קוונטית)

* **Mermin–Peres square.** No assignment of ±1 values (here: Bool, `true` = −1) to the nine observables
  makes every row product +1 and the columns +1, +1, −1 (parity argument; checked over all 512 assignments).
* **Noncontextual bound.** For every deterministic assignment, χ = R₁ + R₂ + R₃ + C₁ + C₂ − C₃ ≤ 4;
  quantum mechanics predicts 6.
* **Experimental axiom.** Trapped ions (Kirchmair et al., Nature 460 (2009) 494): χ = 5.46 ± 0.04.
  The noncontextual bound 4 is excluded; the ideal quantum value 6 is also outside the bar, while
  quantum mechanics with an average correlator visibility of 0.91 lies inside.
* **KCBS.** On a 5-cycle of exclusive events at most 2 can be true (classical bound 2); quantum √5 lies between 2.236 and 2.237.
  The quantum value 5cos(π/5)/(1+cos(π/5)) equals √5, using cos(π/5) = (1+√5)/4.
* **CHSH as a 4-cycle.** a₀b₀ + a₀b₁ + a₁b₀ − a₁b₁ = ±2 for every deterministic assignment; quantum 2√2 is between 2.828 and 2.829,
  and its normalised violation (2√2 − 2)/2 = √2 − 1 lies between 0.414 and 0.415.
-/

namespace WikiPhysics.QuantumContextuality

/-- ±1 value of a Bool (`true` ↦ −1). -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

/-- Mermin–Peres: rows have even parity, the first two columns even, the third odd — impossible. -/
theorem mermin_peres_no_assignment :
    ∀ a b c d e f g h i : Bool,
      ¬ ((xor (xor a b) c = false) ∧ (xor (xor d e) f = false) ∧ (xor (xor g h) i = false) ∧
         (xor (xor a d) g = false) ∧ (xor (xor b e) h = false) ∧ (xor (xor c f) i = true)) := by
  decide

/-- The noncontextual bound on χ for deterministic assignments. -/
theorem chi_noncontextual_le_four :
    ∀ a b c d e f g h i : Bool,
      sgn a * sgn b * sgn c + sgn d * sgn e * sgn f + sgn g * sgn h * sgn i +
      sgn a * sgn d * sgn g + sgn b * sgn e * sgn h - sgn c * sgn f * sgn i ≤ 4 := by
  decide

/-- Kirchmair et al. (2009). -/
axiom chi : ℝ
axiom chi_measured : (pm 5.46 0.04).mem chi

theorem noncontextual_excluded : ¬ (pm 5.46 0.04).mem 4 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem ideal_quantum_outside : ¬ (pm 5.46 0.04).mem 6 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem quantum_visibility_within_error_bar : (pm 5.46 0.04).mem (6 * 0.91) := by
  constructor <;> norm_num

theorem chi_exceeds_noncontextual : (4 : ℝ) < chi := by
  have h := chi_measured.1
  have : (5.46 : ℝ) - 0.04 ≤ chi := h
  linarith

/-- KCBS: exclusive events on a pentagon (no two neighbours both true): at most two are true. -/
theorem kcbs_classical :
    ∀ a b c d e : Bool,
      ¬ (a && b) = true → ¬ (b && c) = true → ¬ (c && d) = true → ¬ (d && e) = true → ¬ (e && a) = true →
      (a.toNat + b.toNat + c.toNat + d.toNat + e.toNat ≤ 2) := by
  decide

theorem kcbs_quantum : (2.236 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.237 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- With cos(π/5) = (1+√5)/4, five times cos²θ = cos(π/5)/(1+cos(π/5)) is √5. -/
theorem kcbs_value (s : ℝ) (hs : s ^ 2 = 5) (hpos : 0 < s) :
    5 * ((1 + s) / 4) / (1 + (1 + s) / 4) = s := by
  have hd : (1 + (1 + s) / 4 : ℝ) ≠ 0 := ne_of_gt (by linarith)
  rw [div_eq_iff hd]
  nlinarith [hs]

theorem chsh_deterministic :
    ∀ a0 a1 b0 b1 : Bool,
      (sgn a0 * sgn b0 + sgn a0 * sgn b1 + sgn a1 * sgn b0 - sgn a1 * sgn b1 = 2) ∨
      (sgn a0 * sgn b0 + sgn a0 * sgn b1 + sgn a1 * sgn b0 - sgn a1 * sgn b1 = -2) := by
  decide

theorem tsirelson : (2.828 : ℝ) < 2 * Real.sqrt 2 ∧ 2 * Real.sqrt 2 < 2.829 := by
  have h1 : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 1.4145 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem chsh_fraction : (0.414 : ℝ) < (2 * Real.sqrt 2 - 2) / 2 ∧ (2 * Real.sqrt 2 - 2) / 2 < 0.415 := by
  have h1 : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 1.4145 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

end WikiPhysics.QuantumContextuality
