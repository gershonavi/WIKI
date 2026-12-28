import WikiPhysics.Basic

/-!
# Czochralski method (תהליך צ'וכרלסקי)

Derivations:
* `scheil`: `N(g) = C₀ (1−g)^k` satisfies `dN/dg = −k N/(1−g)` (mixed melt, no diffusion in the solid);
* `heat_balance`: `k G = ρ L v + k_l G_l` with `G_l ≥ 0` gives `v ≤ k G/(ρ L)`;
* `continuous_feed`: in the steady state the crystal has the concentration of the feed.
Numbers: neck strength, crystal mass, pull rate.

Axioms: segregation coefficients in silicon of phosphorus (0.35) and boron (0.80), handbook values from memory; the bars
± 0.01 are **ours**. `phosphorus_spread`: over 90 % of the melt phosphorus rises by a factor above 4;
`boron_spread`: boron by less than 1.7.

Not checked: material constants (k = 22, L = 1.8e6, strength 2e8 Pa), dislocations, point defects, oxygen.
-/

namespace WikiPhysics.CzochralskiMethod

noncomputable section

open Real

theorem scheil (C k g : ℝ) (hg : g < 1) :
    HasDerivAt (fun x : ℝ => C * (1 - x) ^ k) (-(k * (C * (1 - g) ^ k) / (1 - g))) g := by
  have p : (0 : ℝ) < 1 - g := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) g := by
    simpa using (hasDerivAt_id g).const_sub 1
  have h2 := (h1.rpow_const (p := k) (Or.inl p.ne')).const_mul C
  convert h2 using 1
  rw [Real.rpow_sub_one p.ne']
  field_simp

theorem heat_balance (k G ρ L v q : ℝ) (hρ : 0 < ρ) (hL : 0 < L) (hq : 0 ≤ q) (h : k * G = ρ * L * v + q) :
    v ≤ k * G / (ρ * L) := by
  have : 0 < ρ * L := by positivity
  rw [le_div_iff₀ this]
  linarith

theorem continuous_feed (k Cl Cf : ℝ) (h : 1 * Cf - 1 * (k * Cl) = 0) : k * Cl = Cf := by linarith

axiom kP : ℝ
axiom kP_bar : (pm 0.35 0.01).mem kP
axiom kB' : ℝ
axiom kB'_bar : (pm 0.80 0.01).mem kB'

lemma ten_064 : (4 : ℝ) < (10 : ℝ) ^ (0.64 : ℝ) := by
  have e : ((10 : ℝ) ^ (0.64 : ℝ)) ^ 25 = 10 ^ 16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (0.64 : ℝ) * ((25 : ℕ) : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine lt_of_pow_lt_pow_left₀ 25 (by positivity) ?_
  rw [e]; norm_num

lemma ten_021 : (10 : ℝ) ^ (0.21 : ℝ) < 1.7 := by
  have e : ((10 : ℝ) ^ (0.21 : ℝ)) ^ 100 = 10 ^ 21 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (0.21 : ℝ) * ((100 : ℕ) : ℝ) = ((21 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine lt_of_pow_lt_pow_left₀ 100 (by norm_num) ?_
  rw [e]; norm_num

/-- concentration at `g = 0.9` over that at `g = 0`: `(1/10)^{k−1} = 10^{1−k}` -/
theorem phosphorus_spread : (4 : ℝ) < (10 : ℝ) ^ (1 - kP) := by
  have h : kP ≤ (0.35 : ℝ) + 0.01 := kP_bar.2
  refine lt_of_lt_of_le ten_064 ?_
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem boron_spread : (10 : ℝ) ^ (1 - kB') < 1.7 := by
  have h : (0.80 : ℝ) - 0.01 ≤ kB' := kB'_bar.1
  refine lt_of_le_of_lt ?_ ten_021
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- largest mass on a 3 mm neck, kg -/
theorem neck : (143 : ℝ) < 2e8 * (π * 0.0015 ^ 2) / 9.81 ∧ 2e8 * (π * 0.0015 ^ 2) / 9.81 < (145 : ℝ) := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem ingot : (328 : ℝ) < 2330 * (π * 0.15 ^ 2) * 2 ∧ 2330 * (π * 0.15 ^ 2) * 2 < (330 : ℝ) := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  constructor <;> linarith

/-- mm per minute -/
theorem pull : (0.78 : ℝ) < 22 * 2500 / (2330 * 1.8e6) * 1000 * 60 ∧
    22 * 2500 / (2330 * 1.8e6) * 1000 * 60 < (0.79 : ℝ) := by norm_num

end

end WikiPhysics.CzochralskiMethod
