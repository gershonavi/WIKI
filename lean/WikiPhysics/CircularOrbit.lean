import WikiPhysics.Basic

/-!
# Circular orbit (מסלול מעגלי)

**No experimental axiom.** The article's numbers use the geocentric gravitational constant
`μ = 3.986004418·10¹⁴ m³/s²` (IERS/WGS 84 value) and the sidereal day `86164.0905 s` as
inputs; they are evaluations, not comparisons with a measurement carrying an error bar.

Exact checks:
* `circular_speed`: `μ m/r² = m v²/r ⇔ v² = μ/r` (`m, r > 0`);
* `kepler_third`: with `v = 2πr/T` and `v² = μ/r`, `T² = 4π² r³/μ`;
* `virial`: `E = K + U` with `K = μm/(2r)`, `U = −μm/r` gives `E = −μm/(2r)`, `K = −E`,
  `U = 2E`;
* `escape_ratio`: `v_esc² = 2μ/r = 2 v_c²`, and `√2 − 1 ∈ (0.414, 0.415)`;
* `geo_radius`: `μT²/(4π²)` lies between `(42 164 km)³` and `(42 165 km)³`;
* `schwarzschild_speeds`: the locally measured speed `v² = M/(r − 2M)` (`G = c = 1`) is 1
  at the photon sphere `r = 3M` and `1/4` at the ISCO `r = 6M` (`v = c/2`).
-/

namespace WikiPhysics.CircularOrbit

theorem circular_speed (μ m r v : ℝ) (hm : m ≠ 0) (hr : r ≠ 0) :
    μ * m / r ^ 2 = m * v ^ 2 / r ↔ v ^ 2 = μ / r := by
  constructor
  · intro h; field_simp at h ⊢; nlinarith [h]
  · intro h; rw [h]; field_simp

theorem kepler_third (μ r T : ℝ) (hT : T ≠ 0) (hr : r ≠ 0) (hμ : μ ≠ 0)
    (h : (2 * Real.pi * r / T) ^ 2 = μ / r) : T ^ 2 = 4 * Real.pi ^ 2 * r ^ 3 / μ := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at h ⊢
  linarith

theorem virial (μ m r : ℝ) (hr : r ≠ 0) :
    μ * m / (2 * r) + -(μ * m / r) = -(μ * m / (2 * r)) ∧
      μ * m / (2 * r) = -(-(μ * m / (2 * r))) ∧ -(μ * m / r) = 2 * (-(μ * m / (2 * r))) := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem escape_ratio (μ r : ℝ) : 2 * μ / r = 2 * (μ / r) := by ring

theorem sqrt2_minus_one : (0.414:ℝ) < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 0.415 := by
  have s1 : (1.414:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < (1.415:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem geo_radius :
    (42164e3:ℝ) ^ 3 < 3.986004418e14 * 86164.0905 ^ 2 / (4 * Real.pi ^ 2) ∧
      3.986004418e14 * 86164.0905 ^ 2 / (4 * Real.pi ^ 2) < (42165e3:ℝ) ^ 3 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : 0 < 4 * Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem schwarzschild_speeds (M : ℝ) (hM : M ≠ 0) :
    M / (3 * M - 2 * M) = 1 ∧ M / (6 * M - 2 * M) = 1 / 4 := by
  constructor
  · rw [show 3 * M - 2 * M = M by ring]; field_simp
  · rw [show 6 * M - 2 * M = 4 * M by ring]; field_simp

end WikiPhysics.CircularOrbit
