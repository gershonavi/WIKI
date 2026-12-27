import WikiPhysics.Basic

/-!
# Hydroxyapatite (הידרוקסיאפטיט)

Checks of the worked numbers in the article.

* `molar_mass`: `Ca₅(PO₄)₃(OH)` = `5·40.078 + 3·30.974 + 13·15.999 + 1.008 = 502.307` g/mol,
  and the doubled unit `1004.614` g/mol.
* `mass_fractions`: Ca `∈ (0.398, 0.399)`, P `∈ (0.184, 0.185)` by mass.
* `ca_p_ratio`: `10/6 = 5/3` (stoichiometric) and `9/6 = 3/2` (calcium-deficient, x = 1).
* `charge_neutral`: `Ca₁₀₋ₓ(HPO₄)ₓ(PO₄)₆₋ₓ(OH)₂₋ₓ` is neutral for every `x`:
  `2(10 - x) - 2x - 3(6 - x) - (2 - x) = 0`.
* `balance`: the atom counts of `10 Ca(OH)₂ + 6 H₃PO₄ → Ca₁₀(PO₄)₆(OH)₂ + 18 H₂O`
  (Ca, P, O, H) agree.
* `cell_volume`: `(√3/2) a² c ∈ (527.5, 527.7) Å³` for `a = 9.41`, `c = 6.88`;
  `xray_density`: `1004.614/(N_A · V) ∈ (3.161, 3.163) g/cm³`.
* `bragg_002`: `λ/(2d) = 1.5406/6.88 ∈ (0.2239, 0.2240)`;
  `inv_d2_211`: `(4/3)·7/a² + 1/c² ∈ (0.12653, 0.12654) Å⁻²`;
  `sin_211`: `(λ/2)·√(1/d²) ∈ (0.2739, 0.2741)`.
* `synthesis`: 100 g of HA is `∈ (0.0995, 0.0996)` mol and needs `∈ (73.7, 73.8)` g of
  Ca(OH)₂ and `∈ (58.5, 58.6)` g of H₃PO₄.

Experiment (one axiom):
* `rho_meas` with `rho_meas_bar`: the measured specific gravity of the mineral,
  3.14–3.21 (the published range in mineral data tables, as quoted in the article).
* `density_within_error_bar`: the X-ray density computed from the unit cell lies inside it.
  The lattice parameters `a`, `c` (themselves measured) are used as exact inputs.

Not checked here: the angles `θ` themselves (they need `arcsin`), and the approximate
tissue compositions and critical pH values, which are quoted, not derived.
-/

namespace WikiPhysics.Hydroxyapatite

noncomputable section

theorem molar_mass :
    5 * (40.078 : ℝ) + 3 * 30.974 + 13 * 15.999 + 1.008 = 502.307 ∧
    2 * (502.307 : ℝ) = 1004.614 := by norm_num

theorem mass_fractions :
    0.398 < (400.78 : ℝ) / 1004.614 ∧ (400.78 : ℝ) / 1004.614 < 0.399 ∧
    0.184 < (6 * 30.974 : ℝ) / 1004.614 ∧ (6 * 30.974 : ℝ) / 1004.614 < 0.185 := by norm_num

theorem ca_p_ratio : (10 : ℝ) / 6 = 5 / 3 ∧ (9 : ℝ) / 6 = 3 / 2 := by norm_num

theorem charge_neutral (x : ℝ) : 2 * (10 - x) - 2 * x - 3 * (6 - x) - (2 - x) = 0 := by ring

theorem balance :
    (10 : ℕ) = 10 ∧ (6 : ℕ) = 6 ∧ 10 * 2 + 6 * 4 = 24 + 2 + 18 ∧ 10 * 2 + 6 * 3 = 2 + 18 * 2 := by
  norm_num

def V : ℝ := Real.sqrt 3 / 2 * 9.41 ^ 2 * 6.88

theorem sqrt3_bounds : 1.7320508 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7320509 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem cell_volume : 527.5 < V ∧ V < 527.7 := by
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  unfold V; constructor <;> nlinarith

def rhoX : ℝ := 1004.614 / (6.02214076e23 * (V * 1e-24))

theorem xray_density : 3.161 < rhoX ∧ rhoX < 3.163 := by
  obtain ⟨h1, h2⟩ := cell_volume
  have hV : 0 < V := by linarith
  unfold rhoX
  constructor
  · rw [lt_div_iff₀ (mul_pos (by norm_num) (mul_pos hV (by norm_num)))]; nlinarith
  · rw [div_lt_iff₀ (mul_pos (by norm_num) (mul_pos hV (by norm_num)))]; nlinarith

theorem bragg_002 : 0.2239 < (1.5406 : ℝ) / (2 * 3.44) ∧ (1.5406 : ℝ) / (2 * 3.44) < 0.2240 := by
  norm_num

def invd2 : ℝ := 4 / 3 * 7 / 9.41 ^ 2 + 1 / 6.88 ^ 2

theorem inv_d2_211 : 0.12653 < invd2 ∧ invd2 < 0.12654 := by
  unfold invd2; constructor <;> norm_num

theorem sin_211 : 0.2739 < 1.5406 / 2 * Real.sqrt invd2 ∧ 1.5406 / 2 * Real.sqrt invd2 < 0.2741 := by
  obtain ⟨h1, h2⟩ := inv_d2_211
  have s1 : 0.35571 < Real.sqrt invd2 := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have s2 : Real.sqrt invd2 < 0.35573 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  constructor <;> nlinarith

theorem synthesis :
    (0.0995 < (100 : ℝ) / 1004.614 ∧ (100 : ℝ) / 1004.614 < 0.0996) ∧
    (73.7 < (100 : ℝ) / 1004.614 * 10 * 74.093 ∧ (100 : ℝ) / 1004.614 * 10 * 74.093 < 73.8) ∧
    (58.5 < (100 : ℝ) / 1004.614 * 6 * 97.994 ∧ (100 : ℝ) / 1004.614 * 6 * 97.994 < 58.6) := by
  norm_num

/-! ## Experiment -/

/-- Measured density (specific gravity) of hydroxylapatite, g/cm³. -/
axiom rho_meas : ℝ
/-- Published range 3.14–3.21. -/
axiom rho_meas_bar : (⟨3.14, 3.21⟩ : Bar).mem rho_meas

theorem density_within_error_bar : (⟨3.14, 3.21⟩ : Bar).mem rhoX := by
  obtain ⟨h1, h2⟩ := xray_density
  exact ⟨by linarith, by linarith⟩

end

end WikiPhysics.Hydroxyapatite
