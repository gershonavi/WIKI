import WikiPhysics.Basic

/-!
# Lammert's experiment (ניסוי למרט)

**No experimental axiom.** Lammert's 1929 measurement of the speed distribution of a
mercury beam agreed qualitatively with Maxwell's law; no single number with an error bar
is compared here. The file checks:
* the selector condition: a molecule passes both discs iff its flight time equals the
  time the second disc needs to turn by the offset angle, `L/v = φ/ω ⇔ v = ωL/φ`;
* the beam (flux) distribution `v³ e^{−a v²}` (`a = m/2kT`) has derivative
  `e^{−av²}·v²(3 − 2av²)`, which vanishes at `v² = 3/(2a) = 3kT/m`;
* the worked example: `v = 223 m/s`, `L = 0.4 m`, `φ = 2° = 0.0349 rad` needs
  `ω = vφ/L` between 19.4 and 19.5 rad/s.
-/

namespace WikiPhysics.LammertExperiment

open Real

theorem selector (L v φ ω : ℝ) (hv : v ≠ 0) (hω : ω ≠ 0) (hφ : φ ≠ 0) :
    L / v = φ / ω ↔ v = ω * L / φ := by
  rw [div_eq_div_iff hv hω, eq_div_iff hφ]
  constructor <;> intro h <;> linarith

theorem flux_derivative_factor (a v : ℝ) :
    3 * v ^ 2 - 2 * a * v ^ 4 = v ^ 2 * (3 - 2 * a * v ^ 2) := by ring

theorem flux_peak (a v : ℝ) (ha : a ≠ 0) (hv : v ^ 2 = 3 / (2 * a)) :
    3 * v ^ 2 - 2 * a * v ^ 4 = 0 := by
  rw [flux_derivative_factor]
  have : 2 * a * v ^ 2 = 3 := by rw [hv]; field_simp
  rw [this]; ring

theorem flux_hasDerivAt (a v : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 3 * Real.exp (-a * x ^ 2))
      (Real.exp (-a * v ^ 2) * (v ^ 2 * (3 - 2 * a * v ^ 2))) v := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * v ^ 2) v := by
    simpa using hasDerivAt_pow 3 v
  have h2 : HasDerivAt (fun x : ℝ => -a * x ^ 2) (-a * (2 * v)) v := by
    have := (hasDerivAt_pow 2 v).const_mul (-a)
    simpa using this
  have h3 := h1.mul h2.exp
  convert h3 using 1
  ring

theorem omega_example : (19.4:ℝ) < 223 * 0.0349 / 0.4 ∧ 223 * 0.0349 / 0.4 < (19.5:ℝ) := by
  constructor <;> norm_num

end WikiPhysics.LammertExperiment
