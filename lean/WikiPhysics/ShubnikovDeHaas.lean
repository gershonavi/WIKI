import WikiPhysics.Basic

/-!
# Shubnikov–de Haas effect (אפקט שובניקוב–דה האס)

**Experimental axiom** (unit `10⁻¹⁵ T m²`): in graphene the oscillation frequency is `B_F = β n` with
`β = 1.04 (± 2 %)` (Novoselov et al., Nature 438, 197, 2005; published relative error).
* `graphene_within_error_bar`: `β = h/(4e) = 1.0339`, i.e. four states per orbit (spin × valley), lies inside the bar;
* `spin_only_excluded`, `single_excluded`: degeneracy 2 and 1 lie outside.

Derivations: `onsager_2d` (the frequency from the orbit area and the density), `period` (equal spacing in `1/B`),
`resolved` (`ω_c τ = μ B`).
Numbers: GaAs layer with `3 × 10¹⁵` electrons per m² (6.20 T), cyclotron energy at 3 T, thermal argument at 4.2 K for
the masses 0.067 and 1, and the spacing in copper.

Not checked: the damping factor `X/sinh X`, the phase shift by one half, and the model curves in the figure.
* `degeneracy`: centres spaced h/(eBL) in a width W give eBWL/h states. `bismuth_selenide`: slope 0.00618 per tesla (Cao et al. 2012, as quoted by the English Wikipedia) gives 7.8e16 m⁻². `gaas_ratio`: E_F/ħω_c equals B_F/B for one spin-degenerate parabolic band.
* `dirac_mass`: A = πE²/(ħ²v²) has dA/dE = 2πE/(ħ²v²), so m = E/v²; `graphene_mass`: 0.0205 m_e at 10¹⁶ m⁻². `thermal_exponents`: X = 0.49 and 1.38. The factor X/sinh X and the Dingle factor are not derived.
-/

namespace WikiPhysics.ShubnikovDeHaas

open WikiPhysics

noncomputable section

axiom beta : ℝ
axiom beta_measured : (pm 1.04 0.0208).mem beta

/-- `h/(g e)` in units `10⁻¹⁵ T m²` -/
def slope (g : ℝ) : ℝ := WikiPhysics.h / (g * WikiPhysics.e) / 1e-15

lemma slope4 : (1.0339 : ℝ) < slope 4 ∧ slope 4 < (1.0340 : ℝ) := by
  unfold slope WikiPhysics.h WikiPhysics.e; constructor <;> norm_num

theorem graphene_within_error_bar : (pm 1.04 0.0208).mem (slope 4) := by
  obtain ⟨a, b⟩ := slope4
  constructor
  · show (1.04 : ℝ) - 0.0208 ≤ slope 4
    linarith
  · show slope 4 ≤ (1.04 : ℝ) + 0.0208
    linarith

theorem spin_only_excluded : beta < slope 2 := by
  have h1 : beta ≤ (1.04 : ℝ) + 0.0208 := beta_measured.2
  have h2 : (2 : ℝ) < slope 2 := by unfold slope WikiPhysics.h WikiPhysics.e; norm_num
  linarith

theorem single_excluded : beta < slope 1 := by
  have h1 : beta ≤ (1.04 : ℝ) + 0.0208 := beta_measured.2
  have h2 : (4 : ℝ) < slope 1 := by unfold slope WikiPhysics.h WikiPhysics.e; norm_num
  linarith

/-- `n = g A/(4π²)` and `B_F = ħ A/(2π e)` with `ħ = h/(2π)` give `B_F = h n/(g e)` -/
theorem onsager_2d (A n g h' e' p : ℝ) (hg : g ≠ 0) (he : e' ≠ 0) (hp : p ≠ 0) (hn : n = g * A / (4 * p ^ 2)) :
    h' / (2 * p) * A / (2 * p * e') = h' * n / (g * e') := by
  subst hn
  field_simp
  ring

/-- neighbouring levels cross at fields `B_F/i` and `B_F/(i+1)` -/
theorem period (BF i : ℝ) (hB : BF ≠ 0) (hi : i ≠ 0) (hj : i + 1 ≠ 0) :
    1 / (BF / (i + 1)) - 1 / (BF / i) = 1 / BF := by
  field_simp
  ring

/-- `ω_c τ = (eB/m) τ` and `μ = eτ/m` -/
theorem resolved (e' B m τ : ℝ) : e' * B / m * τ = e' * τ / m * B := by ring

theorem gaas_frequency : (6.20 : ℝ) < WikiPhysics.h * 3e15 / (2 * WikiPhysics.e) ∧
    WikiPhysics.h * 3e15 / (2 * WikiPhysics.e) < (6.21 : ℝ) := by
  unfold WikiPhysics.h WikiPhysics.e; constructor <;> norm_num

/-- cyclotron energy in meV at 3 T for mass 0.067: `ħ B/m · 10³`, `ħ = 1.0545718e-34` -/
theorem gaas_cyclotron : (5.18 : ℝ) < 1.0545718e-34 * 3 / (0.067 * 9.1093837e-31) * 1e3 ∧
    1.0545718e-34 * 3 / (0.067 * 9.1093837e-31) * 1e3 < (5.19 : ℝ) := by
  constructor <;> norm_num

/-- `2π² kT/(ħω_c)` at 4.2 K, with kT = 0.36193 meV -/
theorem thermal_argument : (1.37 : ℝ) < 2 * Real.pi ^ 2 * 0.36193 / 5.1836 ∧
    2 * Real.pi ^ 2 * 0.36193 / 5.1836 < (1.39 : ℝ) ∧
    (20 : ℝ) < 2 * Real.pi ^ 2 * 0.36193 / 0.3473 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have s1 : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have s2 : Real.pi ^ 2 < (9.870 : ℝ) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [lt_div_iff₀ (by norm_num)]; linarith

/-- copper: `B²/B_F` at 10 T with `B_F ≈ 58000 T`, in mT -/
theorem copper_spacing : (1.7 : ℝ) < 10 ^ 2 / 58000 * 1000 ∧ 10 ^ 2 / 58000 * 1000 < (1.8 : ℝ) := by
  constructor <;> norm_num

theorem degeneracy (W L e' B h' : ℝ) (hL : L ≠ 0) (hB : B ≠ 0) (he : e' ≠ 0) (hh : h' ≠ 0) : W / (h' / (e' * B * L)) = e' * B * W * L / h' := by
  first | (field_simp; done) | (field_simp; ring)

theorem bismuth_selenide : |(2 * 1.602177e-19 / (6.62607e-34 * 0.00618) / 1e16 : ℝ) - 7.8| < 0.05 := by rw [abs_lt]; constructor <;> norm_num

/-- `k² = 2πn`; `E_F/(ħω) = ħ² k²/(2m)/(ħ e B/m)` equals `h n/(2e)/B` with `h = 2πħ` -/
theorem gaas_ratio (hb n m e' B p : ℝ) (hh : hb ≠ 0) (hm : m ≠ 0) (he : e' ≠ 0) (hB : B ≠ 0) :
    (hb ^ 2 * (2 * p * n) / (2 * m)) / (hb * e' * B / m) = (2 * p * hb) * n / (2 * e') / B := by
  first | (field_simp; done) | (field_simp; ring)

theorem dirac_mass (E v hb p : ℝ) (hv : v ≠ 0) (hh : hb ≠ 0) (hp : p ≠ 0) :
    hb ^ 2 / (2 * p) * (2 * p * E / (hb ^ 2 * v ^ 2)) = E / v ^ 2 := by
  first | (field_simp; done) | (field_simp; ring)

theorem graphene_mass : (0.0204 * 9.1094e-31 * 1e6 / 1.05457e-34 : ℝ) ^ 2 < Real.pi * 1e16 ∧
    Real.pi * 1e16 < (0.0206 * 9.1094e-31 * 1e6 / 1.05457e-34 : ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · refine lt_trans (b := 3.1415 * 1e16) (by norm_num) (by linarith)
  · refine lt_trans (b := 3.1416 * 1e16) (by linarith) (by norm_num)

theorem thermal_exponents : |(14.693 * 0.067 * 1.5 / 3 : ℝ) - 0.49| < 0.01 ∧ |(14.693 * 0.067 * 4.2 / 3 : ℝ) - 1.38| < 0.01 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.ShubnikovDeHaas
