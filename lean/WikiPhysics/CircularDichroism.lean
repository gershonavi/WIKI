import WikiPhysics.Basic

/-!
# Circular dichroism (דיכרואיזם מעגלי)

**No experimental axiom.** The article's numbers (ellipticity of a protein solution, molar
ellipticity of a fully helical peptide) are evaluations of the definitions with typical
inputs.

Exact checks:
* `ellipticity_tanh`: if the right and left circular components emerge with amplitudes
  `E_R = e^{−kA_R}`, `E_L = e^{−kA_L}` (`k = ln 10 / 2`), the ellipticity satisfies
  `tan θ = (E_R − E_L)/(E_R + E_L) = tanh(k(A_L − A_R)/2)`; for small `ΔA` this is
  `(ln 10/4) ΔA` rad, i.e. `θ[deg] ≈ 32.98 ΔA`;
* `molar_ellipticity_scale`: `[θ] = 100 θ/(c l) = 100·32.98·Δε = 3298 Δε`;
* `protein_example`: 0.1 mg/mL protein with mean residue weight 110 Da in a 1 mm cell and
  `Δε = 11 M⁻¹cm⁻¹`: residue concentration `0.1/110 mol/m³ = 9.09·10⁻⁴ M`, `ΔA = 10⁻³`,
  ellipticity `32.98 mdeg`;
* `helix_example`: `3298.2·(−11) = −36280.2` deg cm² dmol⁻¹.
-/

namespace WikiPhysics.CircularDichroism

theorem ellipticity_tanh (k AR AL : ℝ) :
    (Real.exp (-k * AR) - Real.exp (-k * AL)) / (Real.exp (-k * AR) + Real.exp (-k * AL))
      = Real.tanh (k * (AL - AR) / 2) := by
  set u := k * (AL - AR) / 2 with hu
  set m := Real.exp (-k * (AL + AR) / 2) with hm
  have h1 : Real.exp (-k * AR) = m * Real.exp u := by
    rw [hm, hu, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-k * AL) = m * Real.exp (-u) := by
    rw [hm, hu, ← Real.exp_add]; congr 1; ring
  have hm0 : 0 < m := Real.exp_pos _
  have hd : 0 < Real.exp u + Real.exp (-u) := by positivity
  rw [h1, h2, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp
  try ring

theorem molar_ellipticity_scale (de : ℝ) : 100 * (32.98 * de) = 3298 * de := by ring

theorem protein_example :
    (0.1:ℝ) / 110 = 1 / 1100 ∧ (11:ℝ) * (1 / 1100) * 0.1 = 1e-3 ∧ (32.98:ℝ) * 1e-3 * 1000 = 32.98 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem helix_example : (3298.2:ℝ) * (-11) = -36280.2 := by norm_num

end WikiPhysics.CircularDichroism
