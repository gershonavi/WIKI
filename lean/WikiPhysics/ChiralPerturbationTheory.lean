import WikiPhysics.Basic

/-!
# Chiral perturbation theory (תורת הפרעות כירלית)

**Experimental axioms:** the ππ S-wave scattering lengths measured by NA48/2 (2010,
K_e4 and cusp combined): `a₀⁰ = 0.2210 ± 0.0047 ± 0.0040` and
`a₀² = −0.0429 ± 0.0044 ± 0.0028`; our bars add stat and syst linearly (`±0.0087`,
`±0.0072`).
* `cgl_a00_within_error_bar`, `cgl_a02_within_error_bar`: the two-loop ChPT predictions of
  Colangelo, Gasser and Leutwyler (2001), `0.220` and `−0.0444`, lie inside the bars;
* `lo_a00_outside_error_bar`: the leading-order value `0.160` (Weinberg) does not.

Exact checks:
* `mass_term_curvature`: the mass term `2F²Bm̂ cos(x/F)` (from `(F²B/2)Tr(M(U+U†))`,
  `M = m̂·1`, `U = exp(i x n·τ/F)`) has second derivative `−2Bm̂ cos(x/F)`, i.e. at `x = 0`
  the pion mass is `m² = 2Bm̂ = B(m_u + m_d)` (Gell-Mann–Oakes–Renner);
* `gmor_numbers`: with `m_π = 135 MeV`, `m_u + m_d = 6.9 MeV`, `F = 92.1 MeV`:
  `F²B = F² m_π²/(m_u+m_d) ∈ (281³, 283³) MeV³`;
* `weinberg_counting`: chiral dimension `D = 2 + Σ N_d (d−2) + 2L`; one loop with
  `O(p²)` vertices gives `D = 4`, two loops `D = 6`; tree level with one `O(p⁴)` vertex `D = 4`.
-/

namespace WikiPhysics.ChiralPerturbationTheory

open WikiPhysics

theorem mass_term_first (F B m x : ℝ) (hF : F ≠ 0) :
    HasDerivAt (fun y => 2 * F ^ 2 * B * m * Real.cos (y / F))
      (-(2 * F * B * m * Real.sin (x / F))) x := by
  have h1 : HasDerivAt (fun y : ℝ => y / F) (1 / F) x := (hasDerivAt_id' x).div_const F
  have h2 := ((Real.hasDerivAt_cos (x / F)).comp x h1).const_mul (2 * F ^ 2 * B * m)
  convert h2 using 1
  field_simp
  try ring

theorem mass_term_curvature (F B m x : ℝ) (hF : F ≠ 0) :
    HasDerivAt (fun y => -(2 * F * B * m * Real.sin (y / F)))
      (-(2 * B * m * Real.cos (x / F))) x := by
  have h1 : HasDerivAt (fun y : ℝ => y / F) (1 / F) x := (hasDerivAt_id' x).div_const F
  have h2 := (((Real.hasDerivAt_sin (x / F)).comp x h1).const_mul (2 * F * B * m)).neg
  convert h2 using 1
  field_simp

theorem gmor_at_zero (B m : ℝ) : -(2 * B * m * Real.cos (0 / 1)) = -(2 * B * m) := by simp

theorem gmor_numbers :
    (281:ℝ) ^ 3 < 92.1 ^ 2 * (135 ^ 2 / 6.9) ∧ (92.1:ℝ) ^ 2 * (135 ^ 2 / 6.9) < 283 ^ 3 := by
  constructor <;> norm_num

def chiralDim (L : ℕ) (sumNd : ℤ) : ℤ := 2 + sumNd + 2 * L

theorem weinberg_counting :
    chiralDim 1 0 = 4 ∧ chiralDim 2 0 = 6 ∧ chiralDim 0 (4 - 2) = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

axiom a00 : ℝ
noncomputable def a00Bar : Bar := pm 0.2210 0.0087
axiom a00_bar : a00Bar.mem a00
axiom a02 : ℝ
noncomputable def a02Bar : Bar := pm (-0.0429) 0.0072
axiom a02_bar : a02Bar.mem a02

theorem cgl_a00_within_error_bar : a00Bar.mem 0.220 := by
  show (0.2210:ℝ) - 0.0087 ≤ 0.220 ∧ (0.220:ℝ) ≤ 0.2210 + 0.0087
  constructor <;> norm_num

theorem cgl_a02_within_error_bar : a02Bar.mem (-0.0444) := by
  show (-0.0429:ℝ) - 0.0072 ≤ -0.0444 ∧ (-0.0444:ℝ) ≤ -0.0429 + 0.0072
  constructor <;> norm_num

theorem lo_a00_outside_error_bar : (0.160:ℝ) < a00Bar.lo := by
  show (0.160:ℝ) < 0.2210 - 0.0087
  norm_num

end WikiPhysics.ChiralPerturbationTheory
