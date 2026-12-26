import WikiPhysics.Basic

/-!
# Equipartition theorem (משפט החלוקה השווה)

Checks of the derivations and worked numbers in the article.
Exact SI constants: `k_B = 1.380649e-23 J/K`, `N_A = 6.02214076e23 /mol`, so `R = N_A k_B`.

Exact derivations:
* `mean_energy_from_Z`: for one quadratic degree of freedom `Z(β) ∝ β^{−1/2}`, so
  `−ln Z = ½ ln β + const`, and `⟨E⟩ = −∂ ln Z/∂β = 1/(2β) = ½ k_B T`;
* `power_law_mean`: for `H = a|x|^s` the integration-by-parts identity
  `⟨x ∂H/∂x⟩ = k_B T` gives `s ⟨H⟩ = k_B T`, i.e. `⟨H⟩ = k_B T/s`;
* `virial_star`: a uniform star with `K = (3/2)N k_B T` and `U = −(3/5)GM²/R`, in virial
  equilibrium `2K + U = 0`, has `T = GM²/(5 N k_B R)`.

Numbers (300 K):
* `vrms_He`, `vrms_N2`, `vrms_Xe`: `√(3RT/M) ∈ (1367, 1368)`, `(516, 517)`, `(238, 239)` m/s;
* `graham_UF6`: `√(352.04/349.03) ∈ (1.0043, 1.0044)`;
* `heat_capacities`: `3R/2 ∈ (12.47, 12.48)`, `5R/2 ∈ (20.78, 20.79)`, `3R ∈ (24.94, 24.95)` J/(mol K);
* `haze_height`: `k_B T/(m g)` for 10 MDa lies in (0.025, 0.026) m;
* `brownian_D`: `k_B T/(6πηa)` for a = 0.5 µm in water (η = 1 mPa s) lies in (4.39, 4.40)×10⁻¹³ m²/s;
* `johnson_noise`: `√(4k_B T R Δf)` for 1 MΩ, 10 kHz lies in (12.8, 12.9) µV;
  `kTC_noise`: `√(k_B T/C)` for 1 pF lies in (64.3, 64.4) µV;
* `sun_virial_T`: `G M_☉ m_p/(5 k_B R_☉) ∈ (4.6, 4.7)×10⁶ K`.

Experiment (two axioms, molar heat capacities at 298 K, values from memory; bars are **ours**):
* `Cp_Cu ∈ [24.3, 24.6]` J/(mol K) (tabulated 24.44): `dulong_petit_within_three_percent`;
* `Cp_diamond ∈ [6.0, 6.2]` J/(mol K) (tabulated 6.11): `dulong_petit_fails_diamond` —
  the classical value `3R` exceeds it by more than a factor of 4.
The Einstein-model value for diamond (about 5.98 J/(mol K) with θ_E = 1320 K) is computed in
the article but not checked here.
-/

namespace WikiPhysics.EquipartitionTheorem

noncomputable section

def kB : ℝ := 1.380649e-23
def NA : ℝ := 6.02214076e23
def Rg : ℝ := NA * kB

theorem mean_energy_from_Z (c β : ℝ) (hβ : 0 < β) :
    HasDerivAt (fun b => (1 / 2) * Real.log b + c) (1 / (2 * β)) β := by
  have h := ((Real.hasDerivAt_log hβ.ne').const_mul (1 / 2)).add_const c
  convert h using 1
  field_simp

theorem power_law_mean (s H kT : ℝ) (hs : s ≠ 0) (h : s * H = kT) : H = kT / s := by
  rw [eq_div_iff hs]; linarith

theorem virial_star (N k T G M R : ℝ) (hN : N ≠ 0) (hk : k ≠ 0) (hR : R ≠ 0)
    (h : 2 * ((3 / 2) * N * k * T) + (-(3 / 5) * G * M ^ 2 / R) = 0) :
    T = G * M ^ 2 / (5 * N * k * R) := by
  have hden : 5 * N * k * R ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hN) hk) hR
  rw [eq_div_iff hden]
  field_simp at h
  linarith

theorem vrms_He : (1367 : ℝ) < Real.sqrt (3 * Rg * 300 / 4.0026e-3) ∧
    Real.sqrt (3 * Rg * 300 / 4.0026e-3) < 1368 := by
  unfold Rg NA kB
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem vrms_N2 : (516 : ℝ) < Real.sqrt (3 * Rg * 300 / 28.014e-3) ∧
    Real.sqrt (3 * Rg * 300 / 28.014e-3) < 517 := by
  unfold Rg NA kB
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem vrms_Xe : (238 : ℝ) < Real.sqrt (3 * Rg * 300 / 131.29e-3) ∧
    Real.sqrt (3 * Rg * 300 / 131.29e-3) < 239 := by
  unfold Rg NA kB
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem graham_UF6 : (1.0043 : ℝ) < Real.sqrt (352.04 / 349.03) ∧
    Real.sqrt (352.04 / 349.03) < 1.0044 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem heat_capacities : (12.47 : ℝ) < 3 / 2 * Rg ∧ 3 / 2 * Rg < 12.48 ∧
    (20.78 : ℝ) < 5 / 2 * Rg ∧ 5 / 2 * Rg < 20.79 ∧ (24.94 : ℝ) < 3 * Rg ∧ 3 * Rg < 24.95 := by
  unfold Rg NA kB; norm_num

theorem haze_height : (0.025 : ℝ) < kB * 300 / (1e7 * 1.66054e-27 * 9.81) ∧
    kB * 300 / (1e7 * 1.66054e-27 * 9.81) < 0.026 := by
  unfold kB; norm_num

theorem brownian_D : (4.39e-13 : ℝ) < kB * 300 / (6 * Real.pi * 1e-3 * 0.5e-6) ∧
    kB * 300 / (6 * Real.pi * 1e-3 * 0.5e-6) < 4.40e-13 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : 0 < 6 * Real.pi * 1e-3 * 0.5e-6 := by positivity
  unfold kB
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem johnson_noise : (12.8e-6 : ℝ) < Real.sqrt (4 * kB * 300 * 1e6 * 1e4) ∧
    Real.sqrt (4 * kB * 300 * 1e6 * 1e4) < 12.9e-6 := by
  unfold kB
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem kTC_noise : (64.3e-6 : ℝ) < Real.sqrt (kB * 300 / 1e-12) ∧
    Real.sqrt (kB * 300 / 1e-12) < 64.4e-6 := by
  unfold kB
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem sun_virial_T : (4.6e6 : ℝ) < 6.674e-11 * 1.989e30 * 1.67262e-27 / (5 * kB * 6.957e8) ∧
    6.674e-11 * 1.989e30 * 1.67262e-27 / (5 * kB * 6.957e8) < 4.7e6 := by
  unfold kB; norm_num

/-- Molar heat capacity of copper at 298 K, J/(mol K). -/
axiom Cp_Cu : ℝ
axiom Cp_Cu_bar : (24.3 : ℝ) ≤ Cp_Cu ∧ Cp_Cu ≤ 24.6

/-- Molar heat capacity of diamond at 298 K, J/(mol K). -/
axiom Cp_diamond : ℝ
axiom Cp_diamond_bar : (6.0 : ℝ) ≤ Cp_diamond ∧ Cp_diamond ≤ 6.2

theorem dulong_petit_within_three_percent : |3 * Rg - Cp_Cu| < 0.03 * Cp_Cu := by
  have h1 := heat_capacities; have h2 := Cp_Cu_bar
  obtain ⟨-, -, -, -, h5, h6⟩ := h1
  rw [abs_lt]; constructor <;> linarith

theorem dulong_petit_fails_diamond : 4 * Cp_diamond < 3 * Rg := by
  have h1 := heat_capacities; have h2 := Cp_diamond_bar
  obtain ⟨-, -, -, -, h5, h6⟩ := h1
  linarith

end

end WikiPhysics.EquipartitionTheorem
