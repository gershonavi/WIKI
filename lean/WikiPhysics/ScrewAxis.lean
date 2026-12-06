import WikiPhysics.Basic

/-!
# Screw axis — worked algebra and numbers

* Chasles: the fixed point of the planar part of a rigid motion (example: 90° about z, d = (1,0,2));
* the instantaneous screw axis r = ω × v₀/|ω|²: the velocity there is parallel to ω;
* the eleven crystallographic screw axes and the rotation axes they imply (gcd rule);
* systematic absences: a 2₁ axis along c kills 00l with l odd;
* tellurium (3₁): three atoms per repeat give the density, compared with Bradley (1924).
-/

namespace WikiPhysics.ScrewAxis

/-- 90° rotation about z with d⊥ = (1, 0): the fixed point C = (½, ½) satisfies A C + d⊥ = C,
where A(x, y) = (−y, x). -/
theorem fixed_point_example : (-(1 / 2 : ℝ) + 1 = 1 / 2) ∧ ((1 / 2 : ℝ) + 0 = 1 / 2) := by
  constructor <;> norm_num

/-- The screw built from it maps the origin correctly: rotate (0,0) by 90° about (½, ½)
→ (1, 0), then slide by 2 along z: (1, 0, 2) = A·0 + d. -/
theorem screw_reproduces : let c : ℝ × ℝ := (1 / 2, 1 / 2)
    let rel : ℝ × ℝ := (0 - c.1, 0 - c.2)
    (-rel.2 + c.1, rel.1 + c.2) = ((1 : ℝ), (0 : ℝ)) := by
  simp only [Prod.mk.injEq]; constructor <;> norm_num

/-- In the plane, I − A for a rotation by an angle with cos c, sin s (c² + s² = 1) has
determinant (1 − c)² + s² = 2 − 2c, nonzero unless c = 1 (no rotation). -/
theorem planar_det (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (1 - c) * (1 - c) - (-s) * s = 2 - 2 * c := by
  linear_combination h

/-- Instantaneous screw axis: with r = ω × v₀/|ω|², the velocity v₀ + ω × r equals
(ω·v₀/|ω|²) ω — parallel to ω. Checked componentwise. -/
theorem isa (w1 w2 w3 v1 v2 v3 : ℝ) (h : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 ≠ 0) :
    let n := w1 ^ 2 + w2 ^ 2 + w3 ^ 2
    let r1 := (w2 * v3 - w3 * v2) / n
    let r2 := (w3 * v1 - w1 * v3) / n
    let r3 := (w1 * v2 - w2 * v1) / n
    let p := (w1 * v1 + w2 * v2 + w3 * v3) / n
    v1 + (w2 * r3 - w3 * r2) = p * w1 ∧ v2 + (w3 * r1 - w1 * r3) = p * w2 ∧
      v3 + (w1 * r2 - w2 * r1) = p * w3 := by
  intro n r1 r2 r3 p
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [n, r1, r2, r3, p]; first | (field_simp; ring) | field_simp)

/-- Worked numbers: ω = (0,0,2), v₀ = (1,0,0.5) → r = (0, ½, 0), pitch ω·v₀/|ω|² = ¼. -/
theorem isa_example : (2 * 1 - 0 * 0.5 : ℝ) / 4 = 1 / 2 ∧ (0 * 1 + 0 * 0 + 2 * 0.5 : ℝ) / 4 = 1 / 4 := by
  constructor <;> norm_num

/-- The crystallographic screw axes n_m (n ∈ {2,3,4,6}, 1 ≤ m < n) number 1 + 2 + 3 + 5 = 11. -/
theorem eleven_screw_axes : (2 - 1) + (3 - 1) + (4 - 1) + (6 - 1) = 11 := by norm_num

/-- gcd rule: 4₂, 6₂, 6₄ contain 2-fold axes, 6₃ a 3-fold axis. -/
theorem gcd_rule : Nat.gcd 4 2 = 2 ∧ Nat.gcd 6 2 = 2 ∧ Nat.gcd 6 4 = 2 ∧ Nat.gcd 6 3 = 3 := by
  decide

/-- Systematic absence: the pair of atoms at z and z + ½ contributes e^{2πilz}(1 + e^{iπl}),
and e^{iπl} = (−1)^l, so for odd l the factor 1 + (−1)^l vanishes. -/
theorem absence (k : ℕ) : (1 : ℤ) + (-1) ^ (2 * k + 1) = 0 := by
  rw [pow_succ, pow_mul]; norm_num

/-- Rifling: 940 m/s through a 1-in-178-mm twist: 940/0.178 ∈ (5280, 5282) revolutions/s. -/
theorem rifle_spin : (5280 : ℝ) < 940 / 0.178 ∧ (940 : ℝ) / 0.178 < 5282 := by
  constructor <;> norm_num

/-- Tellurium, P3₁21, a = 4.454 Å, c = 5.924 Å (Bradley 1924): three atoms (mass 127.60 u) per
cell of volume (√3/2)a²c. Density (g/cm³) = 3·127.60·1.66054 / ((√3/2)·a²·c). -/
noncomputable def rhoTe : ℝ := 3 * 127.60 * 1.66054 * 2 / (Real.sqrt 3 * 4.454 ^ 2 * 5.924)

theorem rhoTe_bounds : (6.24 : ℝ) < rhoTe ∧ rhoTe < 6.25 := by
  have h1 : (1.7320 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 3 < (1.7321 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < Real.sqrt 3 * 4.454 ^ 2 * 5.924 := by positivity
  unfold rhoTe
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Measured density of tellurium (Bradley 1924): 6.31 ± 0.08 g/cm³. -/
axiom rhoMeas : ℝ
axiom rhoMeas_measured : (pm 6.31 0.08).mem rhoMeas

theorem three_per_turn_within_error_bar : (pm 6.31 0.08).mem rhoTe := by
  obtain ⟨h1, h2⟩ := rhoTe_bounds
  constructor
  · change (6.31 : ℝ) - 0.08 ≤ _; linarith
  · change _ ≤ (6.31 : ℝ) + 0.08; linarith

/-- With only two atoms per repeat (a 2₁-type chain in the same cell) the density would be
2/3 of that, below 4.17 g/cm³: excluded. -/
theorem two_per_turn_excluded : ¬ (pm 6.31 0.08).mem (2 / 3 * rhoTe) := by
  obtain ⟨h1, h2⟩ := rhoTe_bounds
  rintro ⟨a, b⟩
  change (6.31 : ℝ) - 0.08 ≤ _ at a
  linarith

end WikiPhysics.ScrewAxis
