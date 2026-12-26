import WikiPhysics.Basic

/-!
# Quantum well — באר קוונטית

Exact checks of the derivations in the article:
* `infinite_scaling`: since `E ∝ 1/L²`, halving the width multiplies every level by 4;
* `even_matching`: for an even state `ψ = cos(kz)` inside and `A e^{−κ|z|}` outside, continuity of
  `ψ` and `ψ'` at `z = L/2` forces `κ = k tan(kL/2)`;
* `circle_relation`: `E = ħ²k²/2m` and `V₀ − E = ħ²κ²/2m` give `k² + κ² = 2mV₀/ħ²`;
* `R_squared`: for m* = 0.067 m_e, V₀ = 0.24 eV, L = 10 nm, `R² = (L/2)² 2m*V₀/ħ² ∈ (10.5, 10.6)`
  (CODATA bar on m_e), and `bound_states`: `2 < 2R/π < 3` for `R ∈ (3.24, 3.26)`, i.e. three
  bound states;
* `exciton_2d`: the 2D hydrogen series `R_y/(n − ½)²` gives `4 R_y` for n = 1;
* `qcse_coefficient`: `(15 − π²)/(24π⁴) ∈ (0.002194, 0.002195)`;
* `emission_10nm`: `hc/E` for E = 1.4620 eV lies in (848.0, 848.1) nm (exact SI constants).

**Experimental axiom (our bar).** The room-temperature band gap of GaAs,
`EgGaAs ∈ [1.420, 1.428]` eV (our bar around 1.424 eV). `emission_range`: with the confinement
energies of the article (32.4 + 5.6 meV for a 10 nm well), the emission wavelength `hc/(E_g + 0.038 eV)`
lies in (845, 851) nm. The confinement energies come from the numerical solution of the article
and are inputs here.
-/

namespace WikiPhysics.QuantumWell

open Real

theorem infinite_scaling (E1 L : ℝ) (hL : L ≠ 0) : E1 * L ^ 2 / (L / 2) ^ 2 = 4 * E1 := by
  first | (field_simp; ring) | field_simp

theorem even_matching (k κ A L : ℝ) (hc : Real.cos (k * L / 2) ≠ 0)
    (h1 : Real.cos (k * L / 2) = A * Real.exp (-κ * L / 2))
    (h2 : -k * Real.sin (k * L / 2) = -κ * (A * Real.exp (-κ * L / 2))) :
    κ = k * Real.tan (k * L / 2) := by
  have h3 : k * Real.sin (k * L / 2) = κ * Real.cos (k * L / 2) := by
    rw [h1]; linarith
  rw [Real.tan_eq_sin_div_cos, eq_comm, mul_div_assoc', div_eq_iff hc]
  exact h3

theorem circle_relation (hb m k κ V0 E : ℝ) (hm : m ≠ 0) (hh : hb ≠ 0)
    (hE : E = hb ^ 2 * k ^ 2 / (2 * m)) (hV : V0 - E = hb ^ 2 * κ ^ 2 / (2 * m)) :
    k ^ 2 + κ ^ 2 = 2 * m * V0 / hb ^ 2 := by
  have hV0 : V0 = hb ^ 2 * k ^ 2 / (2 * m) + hb ^ 2 * κ ^ 2 / (2 * m) := by linarith
  rw [hV0]
  first | (field_simp; ring) | field_simp

theorem R_squared :
    (10.5 : ℝ) < (5e-9) ^ 2 * (2 * (0.067 * m_e) * (0.24 * e)) * (4 * π ^ 2) / h ^ 2 ∧
    (5e-9 : ℝ) ^ 2 * (2 * (0.067 * m_e) * (0.24 * e)) * (4 * π ^ 2) / h ^ 2 < 10.6 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨m1, m2⟩ := m_e_bar
  have hm := m_e_pos
  have s1 : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) p1.le 2
  have s2 : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le p2.le 2
  have a1 : (3.1415 : ℝ) ^ 2 * 9.1093837111e-31 ≤ π ^ 2 * m_e :=
    mul_le_mul s1 m1 (by norm_num) (by positivity)
  have a2 : π ^ 2 * m_e ≤ (3.1416 : ℝ) ^ 2 * 9.1093837167e-31 :=
    mul_le_mul s2 m2 hm.le (by norm_num)
  have hh : (0 : ℝ) < h ^ 2 := by unfold h; norm_num
  have r : (5e-9 : ℝ) ^ 2 * (2 * (0.067 * m_e) * (0.24 * e)) * (4 * π ^ 2) =
      ((5e-9 : ℝ) ^ 2 * 2 * 0.067 * 0.24 * e * 4) * (π ^ 2 * m_e) := by ring
  rw [r]
  constructor
  · rw [lt_div_iff₀ hh]; unfold e h; nlinarith
  · rw [div_lt_iff₀ hh]; unfold e h; nlinarith

theorem bound_states (R : ℝ) (h1 : 3.24 < R) (h2 : R < 3.26) : 2 < 2 * R / π ∧ 2 * R / π < 3 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < π := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem exciton_2d (Ry : ℝ) : Ry / ((1 : ℝ) - 1 / 2) ^ 2 = 4 * Ry := by
  rw [show ((1 : ℝ) - 1 / 2) ^ 2 = 1 / 4 by norm_num]
  ring

theorem qcse_coefficient : (0.002194 : ℝ) < (15 - π ^ 2) / (24 * π ^ 4) ∧
    (15 - π ^ 2) / (24 * π ^ 4) < 0.002195 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have s1 : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) p1.le 2
  have s2 : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le p2.le 2
  have q1 : (3.1415 : ℝ) ^ 4 ≤ π ^ 4 := pow_le_pow_left₀ (by norm_num) p1.le 4
  have q2 : π ^ 4 ≤ (3.1416 : ℝ) ^ 4 := pow_le_pow_left₀ Real.pi_pos.le p2.le 4
  have hd : 0 < 24 * π ^ 4 := by positivity
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- `hc/e` in nm·eV. -/
noncomputable def hc_nm_eV : ℝ := h * c / e * 1e9

theorem emission_10nm : (848.0 : ℝ) < hc_nm_eV / 1.4620 ∧ hc_nm_eV / 1.4620 < 848.1 := by
  unfold hc_nm_eV h c e; norm_num

/-- Room-temperature band gap of GaAs (eV). -/
axiom EgGaAs : ℝ
/-- Our bar around 1.424 eV. -/
axiom EgGaAs_bar : (1.420 : ℝ) ≤ EgGaAs ∧ EgGaAs ≤ 1.428

theorem emission_range : (845 : ℝ) < hc_nm_eV / (EgGaAs + 0.038) ∧ hc_nm_eV / (EgGaAs + 0.038) < 851 := by
  obtain ⟨a, b⟩ := EgGaAs_bar
  have hp : (0 : ℝ) < EgGaAs + 0.038 := by linarith
  have hb1 : (1239.841 : ℝ) < hc_nm_eV ∧ hc_nm_eV < 1239.843 := by unfold hc_nm_eV h c e; norm_num
  obtain ⟨c1, c2⟩ := hb1
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.QuantumWell
