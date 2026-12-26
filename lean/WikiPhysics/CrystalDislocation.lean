import WikiPhysics.Basic

/-!
# Dislocation (נקע (גבישים))

Material inputs for copper (shear modulus `G = 46 GPa`, lattice constant `a = 0.3615 nm`,
stacking-fault energy `45 mJ/m²`) are typical handbook values quoted approximately, from memory.

Exact derivations:
* `frenkel_max`: the sinusoidal shear-stress law `τ = (Gb/2πa) sin(2πx/b)` is at most `Gb/(2πa)`,
  and for `a = b` this is `G/2π`;
* `screw_energy`: integrating the strain-energy density `½G(b/2πr)²` over the area `2πr dr`
  from `r₀` to `R` gives `(Gb²/4π) ln(R/r₀)`;
* `frank_rule`: the dissociation `a/2[1 1 0] → a/6[2 1 1] + a/6[1 2 −1]` conserves the Burgers
  vector, and `b² = a²/2` drops to `2·(a²/6) = a²/3` (in units of a²);
* `orowan`: `γ̇ = ρ b v` solved for v;
* `frank_read`: `τ = Gb/L`; `taylor`: `τ = αGb√ρ` with `√ρ` given.

Numbers (copper):
* `burgers_Cu`: `b = a/√2 ∈ (0.2556, 0.2557)` nm (stated via `b² = a²/2`);
* `frenkel_Cu`: `G/(2π) ∈ (7.32, 7.33)` GPa;
* `frank_read_Cu`: for L = 1 µm, `Gb/L ∈ (11.75, 11.77)` MPa;
* `taylor_Cu`: α = 0.3, ρ = 10¹⁴ m⁻², `αGb√ρ ∈ (35.2, 35.3)` MPa;
* `orowan_Cu`: `v = γ̇/(ρb)` for γ̇ = 10⁻³ s⁻¹, ρ = 10¹² m⁻² lies in (3.91, 3.92)×10⁻⁶ m/s.

Experiment (one axiom):
* `crss_Cu`: the critical resolved shear stress of annealed high-purity copper single crystals,
  of order 1 MPa; the bar `[0.3, 1.0]` MPa is **ours** (an order-of-magnitude bracket).
  `perfect_crystal_excluded`: the Frenkel strength exceeds it by more than a factor of 7000,
  so slip cannot proceed by rigid sliding of whole planes.
-/

namespace WikiPhysics.CrystalDislocation

noncomputable section

theorem frenkel_max (G b a x : ℝ) (hG : 0 ≤ G) (hb : 0 ≤ b) (ha : 0 < a) :
    G * b / (2 * Real.pi * a) * Real.sin (2 * Real.pi * x / b) ≤ G * b / (2 * Real.pi * a) := by
  have hk : 0 ≤ G * b / (2 * Real.pi * a) := by positivity
  have hs := Real.sin_le_one (2 * Real.pi * x / b)
  nlinarith

theorem frenkel_a_eq_b (G b : ℝ) (hb : b ≠ 0) : G * b / (2 * Real.pi * b) = G / (2 * Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem screw_energy (G b r0 R : ℝ) (h0 : 0 < r0) (hR : 0 < R) :
    ∫ r in r0..R, G * b ^ 2 / (4 * Real.pi) * r⁻¹ = G * b ^ 2 / (4 * Real.pi) * Real.log (R / r0) := by
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h0 hR]

theorem energy_density_step (G b r : ℝ) (hr : r ≠ 0) :
    (1 / 2) * G * (b / (2 * Real.pi * r)) ^ 2 * (2 * Real.pi * r) = G * b ^ 2 / (4 * Real.pi) * r⁻¹ := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem frank_rule :
    ((1 : ℚ) / 2 * 1, (1 : ℚ) / 2 * 1, (1 : ℚ) / 2 * 0) =
      ((1 : ℚ) / 6 * 2 + 1 / 6 * 1, (1 : ℚ) / 6 * 1 + 1 / 6 * 2, (1 : ℚ) / 6 * 1 + 1 / 6 * (-1)) ∧
    ((1 : ℚ) / 2) ^ 2 * (1 + 1 + 0) = 1 / 2 ∧
    ((1 : ℚ) / 6) ^ 2 * (4 + 1 + 1) + ((1 : ℚ) / 6) ^ 2 * (1 + 4 + 1) = 1 / 3 ∧
    (1 : ℚ) / 3 < 1 / 2 := by
  norm_num

theorem orowan (γdot ρ b v : ℝ) (hρ : ρ ≠ 0) (hb : b ≠ 0) (h : γdot = ρ * b * v) :
    v = γdot / (ρ * b) := by
  rw [eq_div_iff (mul_ne_zero hρ hb)]; linarith

theorem burgers_Cu : (0.2556e-9 : ℝ) ^ 2 < (0.3615e-9) ^ 2 / 2 ∧ (0.3615e-9 : ℝ) ^ 2 / 2 < (0.2557e-9) ^ 2 := by
  norm_num

theorem frenkel_Cu : (7.32e9 : ℝ) < 46e9 / (2 * Real.pi) ∧ 46e9 / (2 * Real.pi) < 7.33e9 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem frank_read_Cu : (11.75e6 : ℝ) < 46e9 * 0.25562e-9 / 1e-6 ∧ (46e9 : ℝ) * 0.25562e-9 / 1e-6 < 11.77e6 := by
  norm_num

theorem taylor_Cu : (35.2e6 : ℝ) < 0.3 * 46e9 * 0.25562e-9 * 1e7 ∧ (0.3 : ℝ) * 46e9 * 0.25562e-9 * 1e7 < 35.3e6 := by
  norm_num

theorem orowan_Cu : (3.91e-6 : ℝ) < 1e-3 / (1e12 * 0.25562e-9) ∧ (1e-3 : ℝ) / (1e12 * 0.25562e-9) < 3.92e-6 := by
  norm_num

/-- Critical resolved shear stress of annealed pure copper single crystals, Pa. -/
axiom crss_Cu : ℝ
axiom crss_Cu_bar : (0.3e6 : ℝ) ≤ crss_Cu ∧ crss_Cu ≤ 1.0e6

theorem perfect_crystal_excluded : 7000 * crss_Cu < 46e9 / (2 * Real.pi) := by
  have := frenkel_Cu; have := crss_Cu_bar; linarith

end

end WikiPhysics.CrystalDislocation
