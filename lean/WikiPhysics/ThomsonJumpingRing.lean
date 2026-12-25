import WikiPhysics.Basic

/-!
# Elihu Thomson's jumping ring (ניסוי אליהו תומסון)

**No experimental axiom.** The demonstration is qualitative (the ring jumps; a cut ring
does not; a cooled ring jumps higher). The file checks the circuit model:
* ring current `I₂ = −iωM I₁/(R + iωL)`: the time average of `I₁I₂` is
  `½ I₀² Re[−iωM(R − iωL)]/(R² + ω²L²)`, and `Re[(−iωM)(R − iωL)] = −ω²ML`
  (real-number form: `0·R − (−ωM)(−ωL) = −ω²ML`) — only the inductive lag gives a
  non-zero average force;
* the repulsion factor `q²/(1 + q²)` with `q = ωL/R` increases strictly with `q`
  (cooling the ring lowers `R`, raises `q` and the force);
* `q = 0.5` gives `0.2`, `q = 4` gives `16/17`.
-/

namespace WikiPhysics.ThomsonJumpingRing

theorem average_product (ω M R L : ℝ) : 0 * R - (-(ω * M)) * (-(ω * L)) = -(ω ^ 2 * M * L) := by
  ring

theorem factor_increasing (q1 q2 : ℝ) (h0 : 0 ≤ q1) (h : q1 < q2) :
    q1 ^ 2 / (1 + q1 ^ 2) < q2 ^ 2 / (1 + q2 ^ 2) := by
  have p1 : 0 < 1 + q1 ^ 2 := by positivity
  have p2 : 0 < 1 + q2 ^ 2 := by positivity
  rw [div_lt_div_iff₀ p1 p2]
  have : q1 ^ 2 < q2 ^ 2 := by nlinarith
  nlinarith

theorem factor_values : (0.5:ℝ) ^ 2 / (1 + 0.5 ^ 2) = 0.2 ∧ (4:ℝ) ^ 2 / (1 + 4 ^ 2) = 16 / 17 := by
  constructor <;> norm_num

end WikiPhysics.ThomsonJumpingRing
