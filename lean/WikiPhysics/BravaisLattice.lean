import Mathlib

/-!
# Bravais lattice (סריג בראווה)

What is checked:
* `points_per_cell`: lattice points per conventional cell: P = 8·(1/8) = 1, I = 1 + 1 = 2,
  C = 1 + 2·(1/2) = 2, F = 1 + 6·(1/2) = 4.
* `det_fcc`, `det_bcc`: the determinants of the integer matrices of the primitive vectors are 2 and
  4, so the primitive cells have volumes `(a/2)³·2 = a³/4` (fcc) and `(a/2)³·4 = a³/2` (bcc)
  (`vol_fcc`, `vol_bcc`); the ratios match 1/4 and 1/2 of the cube.
* `reciprocal_fcc`: for the fcc primitive vectors `(0,1,1), (1,0,1), (1,1,0)` (units `a/2`) and
  the vectors `(−1,1,1), (1,−1,1), (1,1,−1)` (units `2π/a`), the dot products are `2·δᵢⱼ`, so with
  the prefactors `(a/2)(2π/a)·2 = 2π` they form the reciprocal basis, which is bcc.
* `c_tetragonal_is_primitive`: the vectors `(a/2, a/2, 0)` and `(a/2, −a/2, 0)` are orthogonal and of
  equal length `a²/2`, so a base-centred tetragonal lattice is a primitive tetragonal lattice.
* `f_tetragonal_is_i`: the face centre `(a/2, 0, c/2)` equals `(a′+b′)/2 + (0,0,c/2)` with
  `a′ = (a/2, a/2, 0)`, `b′ = (a/2, −a/2, 0)`, so face-centred tetragonal is body-centred.
* `nn_distances`: nearest-neighbour distances squared: sc `a²`, bcc `3a²/4`, fcc `a²/2`.
* `hex_reduced`: for the hexagonal 2D lattice `|a₁·a₂| = |a₁|²/2`, the boundary of the reduced
  region `|a₁·a₂| ≤ |a₁|²/2`.
* `tungsten_density_theory`, `tungsten_within_error_bar`.

**Experimental axiom (our bar).** `rhoW_bar`: the density of tungsten at room temperature lies
between 19.2 and 19.3 g/cm³ (commonly quoted 19.25 g/cm³, from memory; the bar is ours). The
theory is bcc with 2 atoms per cell, `a = 3.1652 Å` and `M = 183.84 g/mol` (inputs from memory).
Not checked: the classification argument that there are exactly 14 lattices, and the figure.
-/

namespace WikiPhysics.BravaisLattice

noncomputable section

theorem points_per_cell :
    (8 : ℚ) * (1 / 8) = 1 ∧ (8 : ℚ) * (1 / 8) + 1 = 2 ∧ (8 : ℚ) * (1 / 8) + 2 * (1 / 2) = 2 ∧
      (8 : ℚ) * (1 / 8) + 6 * (1 / 2) = 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem det_fcc : Matrix.det !![(0 : ℤ), 1, 1; 1, 0, 1; 1, 1, 0] = 2 := by
  simp [Matrix.det_fin_three]

theorem det_bcc : Matrix.det !![(-1 : ℤ), 1, 1; 1, -1, 1; 1, 1, -1] = 4 := by
  simp [Matrix.det_fin_three]

theorem vol_fcc (a : ℝ) : (a / 2) ^ 3 * 2 = a ^ 3 / 4 := by ring
theorem vol_bcc (a : ℝ) : (a / 2) ^ 3 * 4 = a ^ 3 / 2 := by ring

/-- Dot product of integer triples. -/
def dot (u v : ℤ × ℤ × ℤ) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

theorem reciprocal_fcc :
    dot (0, 1, 1) (-1, 1, 1) = 2 ∧ dot (0, 1, 1) (1, -1, 1) = 0 ∧ dot (0, 1, 1) (1, 1, -1) = 0 ∧
    dot (1, 0, 1) (-1, 1, 1) = 0 ∧ dot (1, 0, 1) (1, -1, 1) = 2 ∧ dot (1, 0, 1) (1, 1, -1) = 0 ∧
    dot (1, 1, 0) (-1, 1, 1) = 0 ∧ dot (1, 1, 0) (1, -1, 1) = 0 ∧ dot (1, 1, 0) (1, 1, -1) = 2 := by
  norm_num [dot]

theorem reciprocal_prefactor (a : ℝ) (ha : a ≠ 0) : a / 2 * (2 * Real.pi / a) * 2 = 2 * Real.pi := by
  first | (field_simp; ring) | field_simp

theorem c_tetragonal_is_primitive (a : ℝ) :
    (a / 2) * (a / 2) + (a / 2) * (-(a / 2)) + 0 * 0 = 0 ∧
      (a / 2) ^ 2 + (a / 2) ^ 2 = a ^ 2 / 2 ∧ (a / 2) ^ 2 + (-(a / 2)) ^ 2 = a ^ 2 / 2 := by
  refine ⟨by ring, by ring, by ring⟩

theorem f_tetragonal_is_i (a c : ℝ) :
    ((a / 2 + a / 2) / 2, (a / 2 + -(a / 2)) / 2 + 0, (0 + 0) / 2 + c / 2) = (a / 2, (0 : ℝ), c / 2) := by
  simp only [Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem nn_distances (a : ℝ) :
    (a / 2) ^ 2 * 3 = 3 * a ^ 2 / 4 ∧ (a / 2) ^ 2 * 2 = a ^ 2 / 2 ∧ a ^ 2 * 1 = a ^ 2 := by
  refine ⟨by ring, by ring, by ring⟩

/-- Hexagonal 2D lattice: `a₁ = (1, 0)`, `a₂ = (1/2, √3/2)`. -/
theorem hex_reduced : |(1 : ℝ) * (1 / 2) + 0 * (Real.sqrt 3 / 2)| = (1 ^ 2 + 0 ^ 2) / 2 ∧
    (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · norm_num
  · nlinarith [h]

/-- Atomic mass unit in g (CODATA input). -/
def u_g : ℝ := 1.66053906660e-24

/-- bcc tungsten: `ρ = 2 M u / a³` in g/cm³ with `a = 3.1652e-8 cm`. -/
def rhoW_theory : ℝ := 2 * 183.84 * u_g / (3.1652e-8) ^ 3

theorem tungsten_density_theory : (19.25 : ℝ) < rhoW_theory ∧ rhoW_theory < 19.26 := by
  unfold rhoW_theory u_g; constructor <;> norm_num

axiom rhoW : ℝ
axiom rhoW_bar : (19.2 : ℝ) < rhoW ∧ rhoW < 19.3

theorem tungsten_within_error_bar : |rhoW_theory - rhoW| < 0.06 := by
  have t := tungsten_density_theory
  have m := rhoW_bar
  rw [abs_lt]; constructor <;> linarith [t.1, t.2, m.1, m.2]

end

end WikiPhysics.BravaisLattice
