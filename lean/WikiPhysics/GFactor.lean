import WikiPhysics.Basic

/-!
# g-factor (גורם g)

**Experimental axioms** (CODATA 2022 values with published one-sigma errors; positive sign used
for the electron):
* electron `|g_e| = 2.00231930436092 ± 0.00000000000036`;
* proton `g_p = 5.5856946893 ± 0.0000000016`; neutron `g_n = −3.82608552 ± 0.00000090`.

Comparison with theory:
* `dirac_electron_excluded`, `dirac_proton_excluded`: the Dirac value 2 lies outside both bars;
* `schwinger_close`: `2(1 + α/2π)` with `1/α = 137.036` differs from every value in the electron
  bar by less than 4e-6 (this tolerance is ours; it shows that the one-loop term gives the
  bulk of the deviation 0.0023 but not all of it);
* `quark_ratio_excluded`, `quark_ratio_close`: the SU(6) quark-model ratio `g_n/g_p = −2/3` is
  excluded, but the measured ratio is within 3 % of it (tolerance ours).

Exact checks:
* `lande_values`: the Landé formula gives 2, 2/3, 4/3, 4/5, 6/5 for S½, P½, P³⁄₂, D³⁄₂, D⁵⁄₂;
* `lande_projection`: `L·J` and `S·J` from the squares, and the resulting `g_J`;
* `orbital_recoil`: with a nucleus of charge `+e` and finite mass `M`,
  `(M/(M+m) − m²/(M(M+m))) = 1 − m/M`;
* `quark_moments`: `(4μ_u − μ_d)/3`, `(4μ_d − μ_u)/3` with `μ_u = −2μ_d` have ratio `−2/3`;
* `deuteron_d_state`: with `μ_p = 2.792847`, `μ_n = −1.913043`, `μ_d = 0.857438`, the S–D mixture
  formula gives a D probability between 0.0392 and 0.0393;
* `zeeman_example`, `penning_example`, `magic_gamma`: worked numbers.

Not checked: the Dirac/Pauli derivation of `g = 2`, the projection theorem, and the figure.
-/

namespace WikiPhysics.GFactor

open WikiPhysics

axiom gE : ℝ
axiom gE_measured : (pm 2.00231930436092 0.00000000000036).mem gE
axiom gP : ℝ
axiom gP_measured : (pm 5.5856946893 0.0000000016).mem gP
axiom gN : ℝ
axiom gN_measured : (pm (-3.82608552) 0.00000090).mem gN

lemma gE_bounds : (2.002319304 : ℝ) < gE ∧ gE < (2.002319305 : ℝ) := by
  obtain ⟨h1, h2⟩ := gE_measured
  have h1' : (2.00231930436092 : ℝ) - 0.00000000000036 ≤ gE := h1
  have h2' : gE ≤ (2.00231930436092 : ℝ) + 0.00000000000036 := h2
  constructor <;> linarith

lemma gP_bounds : (5.58569 : ℝ) < gP ∧ gP < (5.5857 : ℝ) := by
  obtain ⟨h1, h2⟩ := gP_measured
  have h1' : (5.5856946893 : ℝ) - 0.0000000016 ≤ gP := h1
  have h2' : gP ≤ (5.5856946893 : ℝ) + 0.0000000016 := h2
  constructor <;> linarith

lemma gN_bounds : (-3.8261 : ℝ) < gN ∧ gN < (-3.82608 : ℝ) := by
  obtain ⟨h1, h2⟩ := gN_measured
  have h1' : (-3.82608552 : ℝ) - 0.00000090 ≤ gN := h1
  have h2' : gN ≤ (-3.82608552 : ℝ) + 0.00000090 := h2
  constructor <;> linarith

theorem dirac_electron_excluded : gE ≠ 2 := by
  have := gE_bounds.1
  intro h; linarith

theorem dirac_proton_excluded : gP ≠ 2 := by
  have := gP_bounds.1
  intro h; linarith

theorem schwinger_close :
    2 * (1 + 1 / 137.036 / (2 * Real.pi)) - gE < (4e-6 : ℝ) ∧
    (0 : ℝ) < 2 * (1 + 1 / 137.036 / (2 * Real.pi)) - gE := by
  obtain ⟨a, b⟩ := gE_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 2 * Real.pi := by linarith
  have u : 1 / 137.036 / (2 * Real.pi) < (0.00116145 : ℝ) := by
    rw [div_lt_iff₀ hpos]; nlinarith
  have l : (0.00116139 : ℝ) < 1 / 137.036 / (2 * Real.pi) := by
    rw [lt_div_iff₀ hpos]; nlinarith
  constructor <;> linarith

theorem quark_ratio_excluded : gN / gP ≠ -(2 / 3) := by
  obtain ⟨a, _⟩ := gP_bounds
  obtain ⟨_, d⟩ := gN_bounds
  have hp : gP ≠ 0 := by linarith
  have hb := gP_bounds.2
  intro h
  rw [div_eq_iff hp] at h
  linarith

theorem quark_ratio_close : -(2 / 3) * (1.03 : ℝ) < gN / gP ∧ gN / gP < -(2 / 3) := by
  obtain ⟨a, b⟩ := gP_bounds
  obtain ⟨c, d⟩ := gN_bounds
  have hp : 0 < gP := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-- The Landé factor with `g_L = 1`, `g_S = 2`. -/
noncomputable def lande (J L S : ℝ) : ℝ :=
  1 + (J * (J + 1) + S * (S + 1) - L * (L + 1)) / (2 * J * (J + 1))

theorem lande_values :
    lande (1/2) 0 (1/2) = 2 ∧ lande (1/2) 1 (1/2) = 2/3 ∧ lande (3/2) 1 (1/2) = 4/3 ∧
    lande (3/2) 2 (1/2) = 4/5 ∧ lande (5/2) 2 (1/2) = 6/5 := by
  unfold lande
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem lande_projection (j l s LJ SJ gL gS : ℝ) (hj : j ≠ 0)
    (h1 : s = j + l - 2 * LJ) (h2 : l = j + s - 2 * SJ) :
    (gL * LJ + gS * SJ) / j = gL * ((j + l - s) / (2 * j)) + gS * ((j + s - l) / (2 * j)) := by
  have e1 : LJ = (j + l - s) / 2 := by linarith
  have e2 : SJ = (j + s - l) / 2 := by linarith
  rw [e1, e2]
  first | (field_simp; ring) | field_simp

theorem orbital_recoil (m M : ℝ) (hm : 0 < m) (hM : 0 < M) :
    M / (M + m) - m ^ 2 / (M * (M + m)) = 1 - m / M := by
  have h1 : M ≠ 0 := hM.ne'
  have h2 : M + m ≠ 0 := by linarith
  first | (field_simp; ring) | field_simp

theorem quark_moments (d : ℝ) (hd : d ≠ 0) :
    ((4 * d - (-2 * d)) / 3) / ((4 * (-2 * d) - d) / 3) = -(2 / 3) := by
  have h : (4 * (-2 * d) - d) / 3 ≠ 0 := by
    have : (4 * (-2 * d) - d) / 3 = -3 * d := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hd
  rw [div_eq_iff h]; ring

theorem deuteron_d_state :
    (0.0392 : ℝ) < (2.792847 - 1.913043 - 0.857438) / (1.5 * (2.792847 - 1.913043 - 0.5)) ∧
    (2.792847 - 1.913043 - 0.857438) / (1.5 * (2.792847 - 1.913043 - 0.5)) < (0.0393 : ℝ) := by
  constructor <;> norm_num

/-- `μ_B/h = 13.996 GHz/T`: free-electron splitting at 1 T; outer and inner D1 shifts. -/
theorem zeeman_example : (2.00232 : ℝ) * 13.996 > 28.02 ∧ (2.00232 : ℝ) * 13.996 < 28.03 ∧
    (2 * (1/2) - (2/3) * (-(1/2)) : ℝ) = 4/3 ∧ (2 * (1/2) - (2/3) * (1/2) : ℝ) = 2/3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem penning_example : (172 : ℝ) < 0.00115965 * 149000 ∧ 0.00115965 * 149000 < (173 : ℝ) := by
  constructor <;> norm_num

theorem magic_gamma : (29.3 : ℝ) < Real.sqrt (1 + 1 / 0.00116592) ∧
    Real.sqrt (1 + 1 / 0.00116592) < (29.31 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.GFactor
