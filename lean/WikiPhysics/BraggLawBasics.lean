import WikiPhysics.Basic

/-!
# Bragg's law — חוק בראג

* `geometric`: (z − 1) Σ_{j<N} z^j = z^N − 1, the sum over N planes.
* `spacing`: the plane h x + k y + l z = a is at squared distance a²/(h² + k² + l²) from the origin.
* `bcc_rule`, `fcc_rule`, `diamond_rule`: extinction rules through parities.
* `laue`: 2 (2π/λ) sin θ = 2π n/d iff n λ = 2 d sin θ.
* `salt_angle`, `salt_density`: d = 2.820 Å from the angle and a = 5.639 Å from the density 2.165 g/cm³.
* `copper_ratios`: sin² θ in the ratio 3 : 4 : 8.
* `neutron`: λ² for a neutron of 0.0253 eV; `fibre`.

**Experimental axioms.** The certified lattice parameter of silicon powder (NIST SRM 640g), 0.5431109 ± 0.0000080 nm (k = 2, published).
The handbook density of silicon 2.329 g/cm³ with a **bar of our own**, ± 0.001. `density_within_error_bar`: 8 M/(N_A a³) lies inside it
for every a inside the NIST bar.

**Not checked:** the Scherrer formula and the dynamical theory. The sines of the angles are entered as numbers.
-/

namespace WikiPhysics.BraggLawBasics

noncomputable section

/-- Å -/
axiom aSi : ℝ
axiom aSi_bar : (pm 5.431109 0.000080).mem aSi
/-- g/cm³ -/
axiom rhoSi : ℝ
axiom rhoSi_bar : (pm 2.329 0.001).mem rhoSi

theorem geometric (z : ℂ) (N : ℕ) : (z - 1) * ∑ j ∈ Finset.range N, z ^ j = z ^ N - 1 := by
  induction N with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- the foot of the perpendicular is a (h, k, l)/(h² + k² + l²) -/
theorem spacing (a h k l S : ℝ) (hS : S ≠ 0) (e : h ^ 2 + k ^ 2 + l ^ 2 = S) :
    h * (a * h / S) + k * (a * k / S) + l * (a * l / S) = a ∧ (a * h / S) ^ 2 + (a * k / S) ^ 2 + (a * l / S) ^ 2 = a ^ 2 / S := by
  constructor
  · have : h * (a * h / S) + k * (a * k / S) + l * (a * l / S) = a * (h ^ 2 + k ^ 2 + l ^ 2) / S := by ring
    rw [this, e]; field_simp
  · have : (a * h / S) ^ 2 + (a * k / S) ^ 2 + (a * l / S) ^ 2 = a ^ 2 * (h ^ 2 + k ^ 2 + l ^ 2) / S ^ 2 := by ring
    rw [this, e]; field_simp

/-- parities as Fin 2; the phase e^{iπ n} is (−1)^n -/
theorem bcc_rule : ∀ h k l : Fin 2, (1 : ℤ) + (-1) ^ (h.val + k.val + l.val) = if (h.val + k.val + l.val) % 2 = 0 then 2 else 0 := by decide

theorem fcc_rule : ∀ h k l : Fin 2, (1 : ℤ) + (-1) ^ (h.val + k.val) + (-1) ^ (h.val + l.val) + (-1) ^ (k.val + l.val) =
    if h = k ∧ k = l then 4 else 0 := by decide

theorem diamond_rule : (1 : ℂ) + Complex.I ^ 2 = 0 ∧ (1 : ℂ) + Complex.I ^ 4 = 2 := by
  constructor
  · rw [Complex.I_sq]; ring
  · rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num

theorem laue (n lam d s : ℝ) (hl : lam ≠ 0) (hd : d ≠ 0) : 2 * (2 * Real.pi / lam) * s = 2 * Real.pi * n / d ↔ n * lam = 2 * d * s := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show 2 * (2 * Real.pi / lam) * s = (4 * Real.pi * s) / lam by ring, div_eq_div_iff hl hd]
  constructor
  · intro h
    have h1 : (2 * Real.pi) * (n * lam - 2 * d * s) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (mul_ne_zero two_ne_zero hp)
    · linarith
  · intro h
    linear_combination (-(2 * Real.pi)) * h

theorem salt_angle : (2.820 : ℝ) < 1.5406 / (2 * 0.2731) ∧ (1.5406 : ℝ) / (2 * 0.2731) < 2.821 := by constructor <;> norm_num

/-- a³ in units of 10⁻²⁴ cm³ -/
theorem salt_density : (5.638 : ℝ) ^ 3 < 4 * 58.443 / (0.602214076 * 2.165) ∧ (4 * 58.443 / (0.602214076 * 2.165) : ℝ) < 5.640 ^ 3 := by
  constructor <;> norm_num

theorem copper_ratios : (0.1361 : ℝ) / 3 < 0.0455 ∧ (0.0453 : ℝ) < 0.1361 / 3 ∧ |(0.1820 : ℝ) / 4 - 0.1361 / 3| < 0.0002 ∧ |(0.3630 : ℝ) / 8 - 0.1361 / 3| < 0.0002 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem cubic_sums : (1 : ℕ) ^ 2 + 1 ^ 2 + 1 ^ 2 = 3 ∧ (2 : ℕ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 4 ∧ (2 : ℕ) ^ 2 + 2 ^ 2 + 0 ^ 2 = 8 := by norm_num

/-- h²/(2 m E) between (1.79 Å)² and (1.80 Å)² -/
theorem neutron : (1.79e-10 : ℝ) ^ 2 < WikiPhysics.h ^ 2 / (2 * 1.67492750e-27 * (0.0253 * WikiPhysics.e)) ∧
    WikiPhysics.h ^ 2 / (2 * 1.67492750e-27 * (0.0253 * WikiPhysics.e)) < (1.80e-10 : ℝ) ^ 2 := by
  unfold WikiPhysics.h WikiPhysics.e; constructor <;> norm_num

theorem fibre : (535 : ℝ) < 1550 / (2 * 1.447) ∧ (1550 : ℝ) / (2 * 1.447) < 536 := by constructor <;> norm_num

/-- 8 M/(N_A a³) in g/cm³ with a in Å -/
theorem density_bounds : (2.3287 : ℝ) < 8 * 28.0855 / (0.602214076 * aSi ^ 3) ∧ 8 * 28.0855 / (0.602214076 * aSi ^ 3) < (2.3291 : ℝ) := by
  obtain ⟨a1, a2⟩ := aSi_bar
  dsimp only [pm] at a1 a2
  have b1 : (5.4310 : ℝ) ≤ aSi := by linarith
  have b2 : aSi ≤ (5.4312 : ℝ) := by linarith
  have c1 : (5.4310 : ℝ) ^ 3 ≤ aSi ^ 3 := by gcongr
  have c2 : aSi ^ 3 ≤ (5.4312 : ℝ) ^ 3 := by gcongr
  have hp : (0 : ℝ) < 0.602214076 * aSi ^ 3 := by
    have : (0 : ℝ) < 5.4310 ^ 3 := by norm_num
    nlinarith
  constructor
  · rw [lt_div_iff₀ hp]
    have : (2.3287 : ℝ) * (0.602214076 * 5.4312 ^ 3) < 8 * 28.0855 := by norm_num
    nlinarith
  · rw [div_lt_iff₀ hp]
    have : (8 : ℝ) * 28.0855 < 2.3291 * (0.602214076 * 5.4310 ^ 3) := by norm_num
    nlinarith

theorem density_within_error_bar : (pm 2.329 0.001).mem (8 * 28.0855 / (0.602214076 * aSi ^ 3)) := by
  obtain ⟨a, b⟩ := density_bounds
  constructor
  · show (2.329 : ℝ) - 0.001 ≤ _; linarith
  · show _ ≤ (2.329 : ℝ) + 0.001; linarith

end

end WikiPhysics.BraggLawBasics
