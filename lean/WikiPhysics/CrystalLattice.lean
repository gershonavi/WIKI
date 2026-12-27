import WikiPhysics.Basic

/-!
# Crystal lattice — סריג גבישי

Checks of the derivations and worked numbers in the article:
* `miller_example`: intercepts (2, 3, ∞) → reciprocals (1/2, 1/3, 0) → times 6 gives (3, 2, 0);
* `hex_cell_factor`: for α = β = 90°, γ = 120° the cell-volume factor
  `√(1 - cos²α - cos²β - cos²γ + 2 cosα cosβ cosγ)` equals `√3/2`;
* `bcc_fraction`, `fcc_fraction`, `diamond_fraction`: the algebra of the packing fractions
  (`2·(4/3)π(√3/4)³ = π√3/8`, `4·(4/3)π(√2/4)³ = π√2/6`, `8·(4/3)π(√3/8)³ = π√3/16`);
* `packing_numbers`: π/6 ∈ (0.5235, 0.5237), π√3/8 ∈ (0.6801, 0.6803), π√2/6 ∈ (0.7404, 0.7406),
  π√3/16 ∈ (0.3400, 0.3402);
* `cos_two_pi_div_five`: cos(2π/5) = (√5 - 1)/4, and `no_fivefold`: the trace 1 + 2cos(2π/5) of a
  five-fold rotation is not an integer (crystallographic restriction);
* `cu_density`: `4·63.546/(N_A a³)` with a = 3.6149 Å lies in (8.934, 8.937) g/cm³;
* `cu_bragg_111`: for a ∈ [3.6146, 3.6152] Å (our bar) the Bragg sine `λ/(2a/√3)` with
  λ = 1.5406 Å lies in (0.3690, 0.3692).

**Experimental axiom (our bar).** The density of pure iron at room temperature,
`ρ_Fe ∈ [7.870, 7.878]` g/cm³ (around the commonly quoted 7.874; the bar is ours).
`iron_density_within_error_bar`: the X-ray density of a BCC lattice with two atoms per cell,
`2·55.845/(N_A a³)` with a = 2.8665 Å (lattice constant quoted from memory), lies within the bar and within 0.008 g/cm³ of the measured value.
-/

namespace WikiPhysics.CrystalLattice

open Real

theorem miller_example : (6 : ℝ) * (1 / 2) = 3 ∧ (6 : ℝ) * (1 / 3) = 2 ∧ (6 : ℝ) * 0 = 0 := by norm_num

theorem hex_cell_factor :
    Real.sqrt (1 - 0 ^ 2 - 0 ^ 2 - (-1 / 2 : ℝ) ^ 2 + 2 * 0 * 0 * (-1 / 2)) = Real.sqrt 3 / 2 := by
  have h : (1 - 0 ^ 2 - 0 ^ 2 - (-1 / 2 : ℝ) ^ 2 + 2 * 0 * 0 * (-1 / 2)) = (Real.sqrt 3 / 2) ^ 2 := by
    rw [show (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 by ring, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [h]; exact Real.sqrt_sq (by positivity)

theorem s3_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
    _ = 3 * Real.sqrt 3 := by rw [h]

theorem s2_cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
    _ = 2 * Real.sqrt 2 := by rw [h]

theorem bcc_fraction : 2 * (4 / 3) * π * (Real.sqrt 3 / 4) ^ 3 = π * Real.sqrt 3 / 8 := by
  rw [div_pow, s3_cube]; ring

theorem fcc_fraction : 4 * (4 / 3) * π * (Real.sqrt 2 / 4) ^ 3 = π * Real.sqrt 2 / 6 := by
  rw [div_pow, s2_cube]; ring

theorem diamond_fraction : 8 * (4 / 3) * π * (Real.sqrt 3 / 8) ^ 3 = π * Real.sqrt 3 / 16 := by
  rw [div_pow, s3_cube]; ring

theorem s3_bounds : (1.73205 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.73206 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem s2_bounds : (1.41421 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem packing_numbers :
    ((0.5235 : ℝ) < π / 6 ∧ π / 6 < 0.5237) ∧
    ((0.6801 : ℝ) < π * Real.sqrt 3 / 8 ∧ π * Real.sqrt 3 / 8 < 0.6803) ∧
    ((0.7404 : ℝ) < π * Real.sqrt 2 / 6 ∧ π * Real.sqrt 2 / 6 < 0.7406) ∧
    ((0.3400 : ℝ) < π * Real.sqrt 3 / 16 ∧ π * Real.sqrt 3 / 16 < 0.3402) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨t1, t2⟩ := s3_bounds
  obtain ⟨w1, w2⟩ := s2_bounds
  have m1 : (3.1415 : ℝ) * 1.73205 < π * Real.sqrt 3 := mul_lt_mul'' p1 t1 (by norm_num) (by norm_num)
  have m2 : π * Real.sqrt 3 < (3.1416 : ℝ) * 1.73206 :=
    mul_lt_mul'' p2 t2 Real.pi_pos.le (Real.sqrt_nonneg 3)
  have m3 : (3.1415 : ℝ) * 1.41421 < π * Real.sqrt 2 := mul_lt_mul'' p1 w1 (by norm_num) (by norm_num)
  have m4 : π * Real.sqrt 2 < (3.1416 : ℝ) * 1.41422 :=
    mul_lt_mul'' p2 w2 Real.pi_pos.le (Real.sqrt_nonneg 2)
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

theorem cos_two_pi_div_five : Real.cos (2 * π / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h : 2 * π / 5 = 2 * (π / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  linear_combination (1 / 8 : ℝ) * s

theorem no_fivefold (k : ℤ) : (k : ℝ) ≠ 1 + 2 * Real.cos (2 * π / 5) := by
  rw [cos_two_pi_div_five]
  have a1 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  intro hk
  have h1 : (1 : ℝ) < k := by rw [hk]; linarith
  have h2 : (k : ℝ) < 2 := by rw [hk]; linarith
  have i1 : (1 : ℤ) < k := by exact_mod_cast h1
  have i2 : k < (2 : ℤ) := by exact_mod_cast h2
  omega

theorem cu_density : (8.934 : ℝ) < 4 * 63.546 / (NA * (3.6149e-8) ^ 3) ∧
    4 * 63.546 / (NA * (3.6149e-8) ^ 3) < (8.937 : ℝ) := by
  unfold NA; norm_num

theorem cu_bragg_111 (a : ℝ) (h1 : (3.6146 : ℝ) ≤ a) (h2 : a ≤ 3.6152) :
    (0.3690 : ℝ) < 1.5406 / (2 * (a / Real.sqrt 3)) ∧ 1.5406 / (2 * (a / Real.sqrt 3)) < 0.3692 := by
  obtain ⟨t1, t2⟩ := s3_bounds
  have ha : 0 < a := by linarith
  have hs : 0 < Real.sqrt 3 := by linarith
  have e : 1.5406 / (2 * (a / Real.sqrt 3)) = 1.5406 * Real.sqrt 3 / (2 * a) := by
    field_simp
  rw [e]
  have h2a : 0 < 2 * a := by linarith
  constructor
  · rw [lt_div_iff₀ h2a]; nlinarith
  · rw [div_lt_iff₀ h2a]; nlinarith

/-- X-ray density of BCC iron in g/cm³ -/
noncomputable def rhoFeTheory : ℝ := 2 * 55.845 / (NA * (2.8665e-8) ^ 3)

theorem rhoFe_bounds : (7.872 : ℝ) < rhoFeTheory ∧ rhoFeTheory < 7.877 := by
  unfold rhoFeTheory NA; norm_num

axiom rhoFe : ℝ
axiom rhoFe_bar : (7.870 : ℝ) ≤ rhoFe ∧ rhoFe ≤ 7.878

theorem iron_density_within_error_bar :
    (7.870 ≤ rhoFeTheory ∧ rhoFeTheory ≤ 7.878) ∧ |rhoFeTheory - rhoFe| ≤ 0.008 := by
  obtain ⟨a, b⟩ := rhoFe_bounds
  obtain ⟨c1, c2⟩ := rhoFe_bar
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [abs_le]; constructor <;> linarith

end WikiPhysics.CrystalLattice
