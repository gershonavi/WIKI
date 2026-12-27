import WikiPhysics.Basic

/-!
# Chemical vapor deposition (שיקוע אדים כימי)

Checks of the derivations and worked examples of the article.

* **Grove model**: from the steady state `h_g(C_g - C_s) = k_s C_s` follow
  `C_s = h_g C_g/(h_g + k_s)` and `F = h_g k_s C_g/(h_g + k_s)`; the series form
  `1/F = 1/(h_g C_g) + 1/(k_s C_g)`; `F ≤ k_s C_g` and `F ≤ h_g C_g` (each step limits the rate);
  the numerical values `0.01/1.01`, `1/2`, `100/101`.
* **Arrhenius example**: the exponent `E_a/k_B (1/873.15 - 1/923.15)` with `E_a = 1.7 eV` lies in
  `(1.22, 1.23)`, and the 5 °C sensitivity `E_a ΔT/(k_B T²)` at 923.15 K lies in `(0.11, 0.12)`.
  The value of the exponential (`≈ 3.4`) is **not** checked.
* **Mean free path** `k_BT/(√2 π d² p)` with `d = 0.4 nm`, `T = 900 K`: in `(0.17, 0.18) µm` at
  1 atm and in `(0.34, 0.36) mm` at 50 Pa.
* **Balancing** of the silicon-nitride, silane-oxide, phosphorus-glass and tungsten reactions
  (atom counts).
* **Silane budget** for 1 µm of Si on a 300 mm wafer: moles of Si in `(5.85, 5.87)·10⁻³`,
  silane mass in `(0.18, 0.19) g`, growth time 50–100 min.
* **Density of silicon from the lattice**: `ρ = 8M/(N_A a³)` with `M = 28.0855 g/mol` and
  `a = 5.431020511 Å` (inputs, rounded values from memory) lies in `(2.3290, 2.3291) g/cm³`.

**Experimental axiom**: the density of crystalline silicon, `2.3290 g/cm³`, with a bar of
`± 0.0005 g/cm³` that is *ours* (value quoted from memory). `density_within_error_bar`
proves that the lattice formula falls inside it.
-/

namespace WikiPhysics.ChemicalVaporDeposition

open WikiPhysics

noncomputable section

/-! ## Grove model -/

theorem grove_surface_conc (h k Cg Cs : ℝ) (hh : 0 < h) (hk : 0 < k)
    (hss : h * (Cg - Cs) = k * Cs) : Cs = h / (h + k) * Cg := by
  have hs : h + k ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hs]
  linarith

theorem grove_flux (h k Cg : ℝ) (hh : 0 < h) (hk : 0 < k) :
    k * (h / (h + k) * Cg) = h * k / (h + k) * Cg := by
  have hs : h + k ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp | ring

theorem grove_series (h k Cg : ℝ) (hh : 0 < h) (hk : 0 < k) (hC : 0 < Cg) :
    1 / (h * k / (h + k) * Cg) = 1 / (h * Cg) + 1 / (k * Cg) := by
  have hs : h + k ≠ 0 := by positivity
  have h1 : h ≠ 0 := ne_of_gt hh
  have h2 : k ≠ 0 := ne_of_gt hk
  have h3 : Cg ≠ 0 := ne_of_gt hC
  first | (field_simp; ring) | field_simp | ring

theorem grove_le_reaction (h k : ℝ) (hh : 0 < h) (hk : 0 < k) : h * k / (h + k) ≤ k := by
  rw [div_le_iff₀ (by positivity)]; nlinarith

theorem grove_le_transport (h k : ℝ) (hh : 0 < h) (hk : 0 < k) : h * k / (h + k) ≤ h := by
  rw [div_le_iff₀ (by positivity)]; nlinarith

theorem grove_examples :
    (1 : ℝ) * 0.01 / (1 + 0.01) = 1 / 101 ∧ (1 : ℝ) * 1 / (1 + 1) = 0.5 ∧
    (1 : ℝ) * 100 / (1 + 100) = 100 / 101 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem grove_example_decimals : 0.0099 < (1 : ℝ) / 101 ∧ 0.990 < (100 : ℝ) / 101 := by
  constructor <;> norm_num

/-! ## Arrhenius example -/

def arrExp : ℝ := 1.7 * e / kB * (1 / 873.15 - 1 / 923.15)

theorem arrExp_bounds : 1.22 < arrExp ∧ arrExp < 1.23 := by
  unfold arrExp e kB; constructor <;> norm_num

def sens5 : ℝ := 1.7 * e * 5 / (kB * 923.15 ^ 2)

theorem sens5_bounds : 0.11 < sens5 ∧ sens5 < 0.12 := by
  unfold sens5 e kB; constructor <;> norm_num

/-! ## Mean free path -/

def mfp (p : ℝ) : ℝ := kB * 900 / (Real.sqrt 2 * Real.pi * (4e-10) ^ 2 * p)

theorem sqrt2_bounds : 1.4142 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem mfp_bounds_aux (p lo hi : ℝ) (hp : 0 < p)
    (hlo : lo * (1.4143 * 3.1416 * (4e-10) ^ 2 * p) < kB * 900)
    (hhi : kB * 900 < hi * (1.4142 * 3.1415 * (4e-10) ^ 2 * p)) (hl : 0 < lo) (hh : 0 < hi) :
    lo < mfp p ∧ mfp p < hi := by
  obtain ⟨s1, s2⟩ := sqrt2_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hs : 0 < Real.sqrt 2 := by linarith
  have hsp : Real.sqrt 2 * Real.pi < 1.4143 * 3.1416 := by
    have := mul_lt_mul s2 p2.le Real.pi_pos (by norm_num)
    linarith
  have hsp' : 1.4142 * 3.1415 < Real.sqrt 2 * Real.pi := by
    have := mul_lt_mul s1 p1.le (by norm_num) hs.le
    linarith
  have hd : 0 < Real.sqrt 2 * Real.pi * (4e-10) ^ 2 * p := by positivity
  unfold mfp
  constructor
  · rw [lt_div_iff₀ hd]
    have : lo * (Real.sqrt 2 * Real.pi * (4e-10) ^ 2 * p) < lo * (1.4143 * 3.1416 * (4e-10) ^ 2 * p) := by
      apply mul_lt_mul_of_pos_left _ hl
      have : (0 : ℝ) < (4e-10) ^ 2 * p := by positivity
      nlinarith [mul_lt_mul_of_pos_right hsp this]
    linarith
  · rw [div_lt_iff₀ hd]
    have : hi * (1.4142 * 3.1415 * (4e-10) ^ 2 * p) < hi * (Real.sqrt 2 * Real.pi * (4e-10) ^ 2 * p) := by
      apply mul_lt_mul_of_pos_left _ hh
      have : (0 : ℝ) < (4e-10) ^ 2 * p := by positivity
      nlinarith [mul_lt_mul_of_pos_right hsp' this]
    linarith

theorem mfp_atm : 1.7e-7 < mfp 101325 ∧ mfp 101325 < 1.8e-7 :=
  mfp_bounds_aux 101325 1.7e-7 1.8e-7 (by norm_num) (by unfold kB; norm_num)
    (by unfold kB; norm_num) (by norm_num) (by norm_num)

theorem mfp_50Pa : 3.4e-4 < mfp 50 ∧ mfp 50 < 3.6e-4 :=
  mfp_bounds_aux 50 3.4e-4 3.6e-4 (by norm_num) (by unfold kB; norm_num)
    (by unfold kB; norm_num) (by norm_num) (by norm_num)

theorem mfp_ratio : (101325 : ℝ) / 50 = 2026.5 := by norm_num

/-! ## Balancing of reactions (atom counts, left = right) -/

/-- `3 SiH₄ + 4 NH₃ → Si₃N₄ + 12 H₂`: Si, H, N. -/
theorem nitride_silane : (3 : ℕ) = 3 ∧ 3 * 4 + 4 * 3 = 12 * 2 ∧ (4 : ℕ) = 4 := by decide
/-- `3 SiCl₂H₂ + 4 NH₃ → Si₃N₄ + 6 HCl + 6 H₂`: Cl, H. -/
theorem nitride_dcs : 3 * 2 = 6 ∧ 3 * 2 + 4 * 3 = 6 + 6 * 2 := by decide
/-- `SiCl₂H₂ + 2 N₂O → SiO₂ + 2 N₂ + 2 HCl`: Cl, H, N, O. -/
theorem oxide_dcs : 2 = 2 * 1 ∧ 2 = 2 * 1 ∧ 2 * 2 = 2 * 2 ∧ 2 * 1 = 2 := by decide
/-- `4 PH₃ + 5 O₂ → 2 P₂O₅ + 6 H₂`: P, H, O. -/
theorem pglass : 4 = 2 * 2 ∧ 4 * 3 = 6 * 2 ∧ 5 * 2 = 2 * 5 := by decide
/-- `WF₆ + 3 H₂ → W + 6 HF`: F, H. -/
theorem tungsten : 6 = 6 * 1 ∧ 3 * 2 = 6 * 1 := by decide
/-- `2 MCl₅ + 5 H₂ → 2 M + 10 HCl`: Cl, H. -/
theorem pentachloride : 2 * 5 = 10 ∧ 5 * 2 = 10 := by decide

/-! ## Silane budget for 1 µm on a 300 mm wafer -/

def molSi : ℝ := Real.pi * 15 ^ 2 * 1e-4 * 2.329 / 28.0855

theorem molSi_bounds : 5.85e-3 < molSi ∧ molSi < 5.87e-3 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold molSi
  constructor <;> norm_num <;> linarith

theorem silane_mass : 0.18 < molSi * 32.12 ∧ molSi * 32.12 < 0.19 := by
  obtain ⟨a, b⟩ := molSi_bounds
  constructor <;> nlinarith

theorem hydrogen_volume : 0.26 < 2 * molSi * 22.414 ∧ 2 * molSi * 22.414 < 0.27 := by
  obtain ⟨a, b⟩ := molSi_bounds
  constructor <;> nlinarith

theorem growth_time : (1000 : ℝ) / 20 = 50 ∧ (1000 : ℝ) / 10 = 100 := by
  constructor <;> norm_num

/-! ## Density of silicon from the lattice constant -/

/-- `8 M / (N_A a³)` in g/cm³, `a` in cm. -/
def rhoLattice : ℝ := 8 * 28.0855 / (NA * (5.431020511e-8) ^ 3)

theorem rhoLattice_bounds : 2.3290 < rhoLattice ∧ rhoLattice < 2.3291 := by
  unfold rhoLattice NA; constructor <;> norm_num

/-- Measured density of crystalline silicon, g/cm³. -/
axiom rhoSi : ℝ
/-- `2.3290 ± 0.0005 g/cm³`; the bar is ours (value from memory). -/
axiom rhoSi_bar : 2.3285 ≤ rhoSi ∧ rhoSi ≤ 2.3295

theorem density_within_error_bar : 2.3285 ≤ rhoLattice ∧ rhoLattice ≤ 2.3295 := by
  obtain ⟨a, b⟩ := rhoLattice_bounds
  constructor <;> linarith

end

end WikiPhysics.ChemicalVaporDeposition
