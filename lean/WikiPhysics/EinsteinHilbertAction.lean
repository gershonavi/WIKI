import Mathlib

/-!
# Einstein–Hilbert action (פעולת איינשטיין–הילברט)

What is checked:
* `trace_reversal`: `R − ½·4·R = −R`, and `trace_reversed_form`: if `G = R_μν − ½R g_μν = κT_μν`
  and `R = −κT` then `R_μν = κ(T_μν − ½T g_μν)` (component-wise algebra).
* `det_variation_check`: for `diag(−a, b, b, b)`, `−½·3·b·(−ε/b) = 3ε/2`, the first-order change
  of `√(−g) = √(a b³)` when `b → b(1+ε)`.
* `newton_limit`: `κc⁴/2 = 4πG` exactly when `κ = 8πG/c⁴`, and `dust_source`:
  `ρc² − ½ρc² = ½ρc²`.
* `kappa_within_error_bar`: from the CODATA bar on `G`, `κ = 8πG/c⁴` lies between 2.076e-43
  and 2.078e-43 s² kg⁻¹ m⁻¹.
* `schwarzschild_sun`: `2GM☉/c²` lies between 2953 and 2954 m (`GM☉` as input), and
  `surface_ratio`: `2953.25/6.96e8` lies between 4.2e-6 and 4.3e-6.
* `minisuperspace`: `a²ä + aȧ² = d/dt(a²ȧ) − aȧ²`, the integration by parts behind `L ∝ −aȧ²`.
* `critical_density_within_error_bar`: from the axioms on `H₀` and `G`, `ρ_c = 3H₀²/(8πG)` lies
  between 8.39e-27 and 8.68e-27 kg/m³.

**Experimental axioms (published bars).** `newton_G`: CODATA 2018,
`G = 6.67430(15)e-11 m³ kg⁻¹ s⁻²`, used as 6.67415e-11 – 6.67445e-11.
`hubble_constant`: Planck 2018, `H₀ = 67.4 ± 0.5 km s⁻¹ Mpc⁻¹`, used as 66.9 – 67.9.
`c` is exact; `GM☉ = 1.32712440018e20 m³/s²`, the solar radius and the megaparsec are inputs.

Not checked: the variational calculus (Jacobi's formula, the Palatini identity, the boundary
term), the geodesic limit, the FRW curvature scalar and the history.
-/

namespace WikiPhysics.EinsteinHilbertAction

noncomputable section

theorem trace_reversal (R : ℝ) : R - 1 / 2 * 4 * R = -R := by ring

theorem trace_reversed_form (Rmn R g T Tmn κ : ℝ) (hG : Rmn - 1 / 2 * R * g = κ * Tmn)
    (hR : R = -(κ * T)) : Rmn = κ * (Tmn - 1 / 2 * T * g) := by
  rw [hR] at hG
  linear_combination hG

theorem det_variation_check (b ε : ℝ) (hb : b ≠ 0) : -(1 / 2) * 3 * b * (-(ε / b)) = 3 * ε / 2 := by
  first | (field_simp; ring) | field_simp

theorem newton_limit (G c : ℝ) (hc : c ≠ 0) : (8 * Real.pi * G / c ^ 4) * c ^ 4 / 2 = 4 * Real.pi * G := by
  first | (field_simp; ring) | field_simp

theorem dust_source (ρ c : ℝ) : ρ * c ^ 2 - 1 / 2 * (ρ * c ^ 2) = 1 / 2 * ρ * c ^ 2 := by ring

/-- Newton's constant (CODATA 2018), published bar. -/
axiom Gn : ℝ
axiom newton_G : (6.67415e-11 : ℝ) < Gn ∧ Gn < (6.67445e-11 : ℝ)

def cL : ℝ := 299792458

theorem kappa_within_error_bar :
    (2.076e-43 : ℝ) < 8 * Real.pi * Gn / cL ^ 4 ∧ 8 * Real.pi * Gn / cL ^ 4 < (2.078e-43 : ℝ) := by
  obtain ⟨g1, g2⟩ := newton_G
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hc : (0 : ℝ) < cL ^ 4 := by unfold cL; norm_num
  have hpG : 0 < Real.pi * Gn := by positivity
  constructor
  · rw [lt_div_iff₀ hc]; unfold cL; nlinarith [mul_pos (sub_pos.mpr p1) (sub_pos.mpr g1)]
  · rw [div_lt_iff₀ hc]; unfold cL
    nlinarith [mul_pos (sub_pos.mpr p2) (sub_pos.mpr g2), Real.pi_pos]

theorem schwarzschild_sun :
    (2953 : ℝ) < 2 * 1.32712440018e20 / cL ^ 2 ∧ 2 * 1.32712440018e20 / cL ^ 2 < (2954 : ℝ) := by
  unfold cL
  constructor <;> norm_num

theorem surface_ratio : (4.2e-6 : ℝ) < 2953.25 / 6.96e8 ∧ (2953.25 : ℝ) / 6.96e8 < 4.3e-6 := by
  constructor <;> norm_num

theorem minisuperspace (a a' a'' : ℝ) :
    a ^ 2 * a'' + a * a' ^ 2 = (2 * a * a' * a' + a ^ 2 * a'') - a * a' ^ 2 := by ring

/-- Hubble constant in km/s/Mpc (Planck 2018), published bar. -/
axiom H0 : ℝ
axiom hubble_constant : (66.9 : ℝ) < H0 ∧ H0 < (67.9 : ℝ)

def Mpc : ℝ := 3.0856775814913673e22

theorem critical_density_within_error_bar :
    (8.39e-27 : ℝ) < 3 * (H0 * 1e3 / Mpc) ^ 2 / (8 * Real.pi * Gn) ∧
      3 * (H0 * 1e3 / Mpc) ^ 2 / (8 * Real.pi * Gn) < (8.68e-27 : ℝ) := by
  obtain ⟨h1, h2⟩ := hubble_constant
  obtain ⟨g1, g2⟩ := newton_G
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hden : 0 < 8 * Real.pi * Gn := by positivity
  have e : (H0 * 1e3 / Mpc) ^ 2 = H0 ^ 2 * (1e6 / Mpc ^ 2) := by ring
  rw [e]
  have hk : (1.0502e-39 : ℝ) < 1e6 / Mpc ^ 2 ∧ 1e6 / Mpc ^ 2 < (1.0503e-39 : ℝ) := by
    unfold Mpc; constructor <;> norm_num
  obtain ⟨k1, k2⟩ := hk
  have s1 : (66.9 : ℝ) ^ 2 < H0 ^ 2 := by nlinarith
  have s2 : H0 ^ 2 < (67.9 : ℝ) ^ 2 := by nlinarith
  generalize 1e6 / Mpc ^ 2 = k at k1 k2 ⊢
  generalize H0 ^ 2 = h at s1 s2 ⊢
  have hk0 : 0 < k := by linarith
  have hh0 : 0 < h := by linarith
  have hG0 : 0 < Gn := by linarith
  have hpG1 : 3.1415 * 6.67415e-11 < Real.pi * Gn := by
    nlinarith [mul_pos (sub_pos.mpr p1) (sub_pos.mpr g1)]
  have hpG2 : Real.pi * Gn < 3.1416 * 6.67445e-11 := by
    nlinarith [mul_pos (sub_pos.mpr p2) hG0]
  have hhk1 : (66.9 : ℝ) ^ 2 * 1.0502e-39 < h * k := by
    nlinarith [mul_pos (sub_pos.mpr s1) (sub_pos.mpr k1)]
  have hhk2 : h * k < (67.9 : ℝ) ^ 2 * 1.0503e-39 := by
    nlinarith [mul_pos (sub_pos.mpr s2) hk0]
  constructor
  · rw [lt_div_iff₀ hden]; nlinarith
  · rw [div_lt_iff₀ hden]; nlinarith

end

end WikiPhysics.EinsteinHilbertAction
