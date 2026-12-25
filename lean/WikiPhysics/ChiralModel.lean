import WikiPhysics.Basic

/-!
# Chiral model (מודל כירלי)

**Experimental axiom:** the isospin-0 S-wave ππ scattering length measured by NA48/2
(2010, K_e4 and cusp combined): `a₀⁰ = 0.2210 ± 0.0047(stat) ± 0.0040(syst)`; we use the
bar `± 0.0087` (stat and syst added linearly — our conservative choice).
`weinberg_outside_error_bar`: the lowest-order chiral-model (Weinberg 1966) prediction
`7 m_π²/(32π F²) ≈ 0.160` with `m_π = 139.57 MeV`, `F = 92.1 MeV` lies **outside** the bar —
the reason the chiral model must be supplemented by chiral perturbation theory.

Exact checks:
* `su2_unitary`: `U = (σ + i π·τ)/F` with `σ² + π² = F²` satisfies `U†U = 1`; written in
  real components as the quaternion identity
  `(σ² + π₁² + π₂² + π₃²)/F² = 1`;
* `lax_identity`: in any module, `(1−λ)a − (1+λ)b + c = (a − b + c) − λ(a + b)`; hence if
  the equation of motion `a + b = 0` (`∂₊L₋ + ∂₋L₊ = 0`) and the flatness condition
  `a − b + c = 0` (`c = [L₊, L₋]`) hold, the Lax curvature vanishes for every `λ`
  (`lax_flat`);
* `unitarity_energy`: the LO amplitude `t₀⁰ = (2s − m²)/(32πF²)` reaches `1/2` at
  `s = (16πF² + m²)/2`.
-/

namespace WikiPhysics.ChiralModel

open WikiPhysics

theorem su2_unitary (σ p1 p2 p3 F : ℝ) (hF : F ≠ 0) (h : σ ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = F ^ 2) :
    (σ ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2) / F ^ 2 = 1 := by
  rw [h]; field_simp

theorem lax_identity {M : Type*} [AddCommGroup M] [Module ℝ M] (λ' : ℝ) (a b c : M) :
    (1 - λ') • a - (1 + λ') • b + c = (a - b + c) - λ' • (a + b) := by
  simp only [sub_smul, add_smul, one_smul, smul_add]
  abel

theorem lax_flat {M : Type*} [AddCommGroup M] [Module ℝ M] (λ' : ℝ) (a b c : M)
    (heom : a + b = 0) (hflat : a - b + c = 0) : (1 - λ') • a - (1 + λ') • b + c = 0 := by
  rw [lax_identity, heom, hflat, smul_zero, sub_zero]

theorem unitarity_energy (F m : ℝ) (hF : F ≠ 0) :
    (2 * ((16 * Real.pi * F ^ 2 + m ^ 2) / 2) - m ^ 2) / (32 * Real.pi * F ^ 2) = 1 / 2 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

axiom a00 : ℝ
noncomputable def a00Bar : Bar := pm 0.2210 0.0087
axiom a00_bar : a00Bar.mem a00

theorem weinberg_outside_error_bar :
    7 * 139.57 ^ 2 / (32 * Real.pi * 92.1 ^ 2) < a00Bar.lo := by
  have p1 := Real.pi_gt_d2
  show 7 * (139.57:ℝ) ^ 2 / (32 * Real.pi * 92.1 ^ 2) < 0.2210 - 0.0087
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

end WikiPhysics.ChiralModel
