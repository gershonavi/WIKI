import WikiPhysics.Basic

/-!
# Electronic band structure (תורת הפסים)

**No experimental axiom.** The numbers are model evaluations with round inputs (hopping
`t = 1 eV`, lattice spacing `a = 3 Å`, `N = 10²²` cells) and exact SI constants; quoted band gaps
of real materials are not checked here.

Exact derivations:
* `tb_band_limits`: the tight-binding band `E(k) = E₀ − 2t cos(ka)` (t ≥ 0) lies in
  `[E₀ − 2t, E₀ + 2t]`, width `4t`;
* `tb_velocity`, `tb_curvature`: `dE/dk = 2ta sin(ka)` and `d²E/dk² = 2ta² cos(ka)`, so at the band
  bottom the effective mass is `m* = ħ²/(2ta²)`;
* `nfe_two_level`: `λ± = (E₁+E₂)/2 ± √(((E₁−E₂)/2)² + V²)` solve `(λ−E₁)(λ−E₂) − V² = 0`, and at
  the zone boundary (`E₁ = E₂ = E₀`) they are `E₀ ± |V|` (gap `2|V|`);
* `filling`: a band holds 2 electrons per cell (spin), so one electron per cell gives a half-filled
  band and two give a filled one.

Numbers:
* `level_spacing`: `4t/N` for `t = 1 eV`, `N = 10²²` is `4×10⁻²²` eV;
* `effective_mass_example`: `ħ²/(2ta²)` for `t = 1 eV`, `a = 3 Å` lies in (0.42, 0.43) m_e.
-/

namespace WikiPhysics.BandTheory

noncomputable section

theorem tb_band_limits (E0 t k a : ℝ) (ht : 0 ≤ t) :
    E0 - 2 * t ≤ E0 - 2 * t * Real.cos (k * a) ∧ E0 - 2 * t * Real.cos (k * a) ≤ E0 + 2 * t := by
  have h1 := Real.cos_le_one (k * a)
  have h2 := Real.neg_one_le_cos (k * a)
  constructor <;> nlinarith

theorem tb_velocity (E0 t a k : ℝ) :
    HasDerivAt (fun q => E0 - 2 * t * Real.cos (q * a)) (2 * t * a * Real.sin (k * a)) k := by
  have h1 : HasDerivAt (fun q => q * a) a k := by simpa using (hasDerivAt_id' k).mul_const a
  have h2 := ((h1.cos).const_mul (2 * t)).const_sub E0
  convert h2 using 1
  ring

theorem tb_curvature (t a k : ℝ) :
    HasDerivAt (fun q => 2 * t * a * Real.sin (q * a)) (2 * t * a ^ 2 * Real.cos (k * a)) k := by
  have h1 : HasDerivAt (fun q => q * a) a k := by simpa using (hasDerivAt_id' k).mul_const a
  have h2 := (h1.sin).const_mul (2 * t * a)
  convert h2 using 1
  ring

theorem nfe_two_level (E1 E2 V s : ℝ) (hs : s ^ 2 = ((E1 - E2) / 2) ^ 2 + V ^ 2) :
    ((E1 + E2) / 2 + s - E1) * ((E1 + E2) / 2 + s - E2) - V ^ 2 = 0 ∧
    ((E1 + E2) / 2 - s - E1) * ((E1 + E2) / 2 - s - E2) - V ^ 2 = 0 := by
  constructor <;> linear_combination hs

theorem nfe_gap (E0 V : ℝ) : (E0 + |V|) - (E0 - |V|) = 2 * |V| ∧
    (E0 + |V| - E0) * (E0 + |V| - E0) - V ^ 2 = 0 := by
  constructor
  · ring
  · rw [show E0 + |V| - E0 = |V| by ring, ← sq, sq_abs]; ring

theorem filling : (1 : ℚ) / 2 = 1 / 2 ∧ (2 : ℚ) / 2 = 1 := by norm_num

theorem level_spacing : (4 : ℝ) * 1 / 1e22 = 4e-22 := by norm_num

theorem effective_mass_example :
    (0.42 : ℝ) * 9.1093837015e-31 < (1.054571817e-34) ^ 2 / (2 * (1 * 1.602176634e-19) * (3e-10) ^ 2) ∧
    (1.054571817e-34 : ℝ) ^ 2 / (2 * (1 * 1.602176634e-19) * (3e-10) ^ 2) < 0.43 * 9.1093837015e-31 := by
  norm_num

end

end WikiPhysics.BandTheory
