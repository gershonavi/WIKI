import WikiPhysics.Basic

/-!
# Lattice QCD — QCD על סריג

**No experimental axiom.** Lattice QCD predictions (hadron masses, the crossover temperature,
decay constants) are large numerical computations that are not reproduced here; the article
quotes them as published approximate values. This file checks the derivations and the small
worked examples of the article:

* `wilson_beta`: matching the Wilson plaquette action to the Yang–Mills action fixes
  `β g²/(2N) = 1` exactly when `β = 2N/g²`; `beta_su3`: for N = 3, β = 6.0 means g² = 1;
* `plaquette_expansion`: `|1 − cos x − x²/2| ≤ x⁴·5/96` for |x| ≤ 1 (from `Real.cos_bound`),
  and `plaquette_example`: `1 − cos 0.1 ∈ (0.004994, 0.005006)`;
* `naive_doubler`, `wilson_doubler_mass`: the naive lattice momentum `sin(pa)/a` vanishes at
  `pa = π`, where the Wilson term `(r/a)(1 − cos pa)` equals `2r/a`;
* `oscillator_root`: on a time lattice the oscillator correlator decays as `λⁿ` with
  `λ = (2 + q − √(q(4+q)))/2`, `q = a²ω²`, a root of `λ² − (2+q)λ + 1 = 0`
  (equivalently `λ + 1/λ = 2 + q`, i.e. `cosh(aΔE) = 1 + a²ω²/2`);
  `oscillator_example`: for `q = 1/4`, `λ ∈ (0.6096, 0.6097)`;
* `strong_coupling_u1`: the U(1) strong-coupling string tension `σa² = ln(2/β)` at β = 1/2
  is `ln 4 ∈ (1.3862, 1.3863)`;
* `alpha_lat`: `g²/(4π) ∈ (0.0795, 0.0796)` for g² = 1; `b0_quenched`:
  `11/(16π²) ∈ (0.0696, 0.0697)`;
* `crossover_kelvin`: 150 MeV/k_B ∈ (1.740, 1.741)·10¹² K (exact SI constants).
-/

namespace WikiPhysics.LatticeQCD

noncomputable section

open Real

theorem wilson_beta (N g : ℝ) (hN : N ≠ 0) (hg : g ≠ 0) : (2 * N / g ^ 2) * g ^ 2 / (2 * N) = 1 := by
  first | (field_simp; ring) | field_simp

theorem beta_su3 : 2 * (3 : ℝ) / 6.0 = 1 := by norm_num

theorem plaquette_expansion (x : ℝ) (hx : |x| ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 4 * (5 / 96) := Real.cos_bound hx

theorem plaquette_example : (0.004994 : ℝ) < 1 - Real.cos 0.1 ∧ 1 - Real.cos 0.1 < 0.005006 := by
  have hx : |(0.1 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := Real.cos_bound hx
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.1)] at h
  have h2 := abs_le.mp h
  constructor <;> nlinarith [h2.1, h2.2]

theorem naive_doubler (a : ℝ) : Real.sin π / a = 0 := by simp

theorem wilson_doubler_mass (r a : ℝ) : r / a * (1 - Real.cos π) = 2 * r / a := by
  rw [Real.cos_pi]
  ring

theorem oscillator_root (q : ℝ) (hq : 0 ≤ q) :
    ((2 + q - Real.sqrt (q * (4 + q))) / 2) ^ 2 - (2 + q) * ((2 + q - Real.sqrt (q * (4 + q))) / 2) + 1 = 0 := by
  have hs : Real.sqrt (q * (4 + q)) ^ 2 = q * (4 + q) := Real.sq_sqrt (by positivity)
  nlinarith [hs]

theorem oscillator_example :
    (0.6096 : ℝ) < (2 + 1 / 4 - Real.sqrt (1 / 4 * (4 + 1 / 4))) / 2 ∧
    (2 + 1 / 4 - Real.sqrt (1 / 4 * (4 + 1 / 4))) / 2 < (0.6097 : ℝ) := by
  have h0 : (1 / 4 : ℝ) * (4 + 1 / 4) = 1.0625 := by norm_num
  rw [h0]
  have l : (1.0306 : ℝ) < Real.sqrt 1.0625 := by
    have h : (1.0306 : ℝ) = Real.sqrt (1.0306 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have u : Real.sqrt 1.0625 < (1.0308 : ℝ) := by
    have h : (1.0308 : ℝ) = Real.sqrt (1.0308 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

theorem strong_coupling_u1 : (1.3862 : ℝ) < Real.log (2 / (1 / 2)) ∧ Real.log (2 / (1 / 2)) < 1.3863 := by
  have h0 : (2 : ℝ) / (1 / 2) = 2 ^ 2 := by norm_num
  rw [h0, Real.log_pow]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  push_cast
  constructor <;> linarith

theorem alpha_lat : (0.0795 : ℝ) < 1 / (4 * π) ∧ 1 / (4 * π) < 0.0796 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 4 * π := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem b0_quenched : (0.0696 : ℝ) < 11 / (16 * π ^ 2) ∧ 11 / (16 * π ^ 2) < 0.0697 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp2a : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hp2b : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hp : 0 < 16 * π ^ 2 := by nlinarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem crossover_kelvin : (1.740e12 : ℝ) < 150e6 * e / kB ∧ 150e6 * e / kB < 1.741e12 := by
  unfold e kB
  norm_num

end

end WikiPhysics.LatticeQCD
