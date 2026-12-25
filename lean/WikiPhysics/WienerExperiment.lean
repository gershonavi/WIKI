import WikiPhysics.Basic

/-!
# Wiener's experiment (ניסוי וינר)

**No experimental axiom.** Wiener's 1890 result is qualitative (where the photographic film
is darkened); no number with an error bar is compared. The file checks the wave optics:
* reflection from an ideal mirror (`E` changes sign): `cos(kz − ωt) − cos(−kz − ωt) =
  2 sin(kz) sin(ωt)` — a standing wave with a node of `E` at the mirror (`z = 0`);
* the magnetic field adds with the same sign: `cos(kz − ωt) + cos(kz + ωt) = 2 cos(kz) cos(ωt)`
  — an antinode of `B` at the mirror;
* the fringe spacing along a film tilted by angle `φ`: `Λ = λ/(2 sin φ)`; for
  `λ = 550 nm` and `sin φ = 0.001164` (4 arc minutes) it is between 236 and 237 μm;
* at 45° incidence the p-polarized incident and reflected `E` vectors are orthogonal
  (`(1, 1)·(1, −1) = 0`), so they cannot interfere.
-/

namespace WikiPhysics.WienerExperiment

open Real

theorem standing_E (k z ω t : ℝ) :
    Real.cos (k * z - ω * t) - Real.cos (-(k * z) - ω * t) = 2 * Real.sin (k * z) * Real.sin (ω * t) := by
  have h : -(k * z) - ω * t = -(k * z + ω * t) := by ring
  rw [h, Real.cos_neg, Real.cos_sub, Real.cos_add]
  ring

theorem standing_B (k z ω t : ℝ) :
    Real.cos (k * z - ω * t) + Real.cos (k * z + ω * t) = 2 * Real.cos (k * z) * Real.cos (ω * t) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

theorem node_at_mirror (k ω t : ℝ) : 2 * Real.sin (k * 0) * Real.sin (ω * t) = 0 := by
  simp

theorem fringe_spacing : (236e-6:ℝ) < 550e-9 / (2 * 0.001164) ∧ 550e-9 / (2 * 0.001164) < (237e-6:ℝ) := by
  constructor <;> norm_num

theorem p_pol_orthogonal : (1:ℝ) * 1 + 1 * (-1) = 0 := by norm_num

end WikiPhysics.WienerExperiment
