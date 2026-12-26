import WikiPhysics.Basic

/-!
# Projective representation — הצגה פרויקטיבית

**No experimental axiom.** This is a mathematical article; the file checks its worked examples.

* Klein four-group `V = Z₂ × Z₂` (as `Bool × Bool`) with `U(a, b) = Xᵃ Zᵇ`, where
  `X = (0 1; 1 0)` and `Z = (1 0; 0 −1)` are integer 2×2 matrices (stored as quadruples):
  `XZ_anticommute` (XZ = −ZX), `X_sq`, `Z_sq`, `projective_law`
  (`U(g)U(h) = c(g,h) U(gh)` for all 16 pairs, with `c(g,h) = (−1)^{b_g a_h}`),
  `cocycle_condition` (the 2-cocycle identity for all 64 triples);
* `coboundary_symmetric`: a coboundary `s(g)s(h)/s(gh)` is symmetric in `g, h` for an abelian
  group, and `klein_not_linearizable`: no nonzero complex rescaling `s` turns this `c` into the
  trivial cocycle (because `c(Z,X) = −1 ≠ 1 = c(X,Z)`), so the class in `H²(V, ℂ*)` is nontrivial;
* `spin_half_2pi`, `spin_half_4pi`: `exp(−i·2π·½) = −1`, `exp(−i·4π·½) = 1`;
* `galilean_phase`: boost-then-translate and translate-then-boost differ by the phase
  `e^{ika}` (`k = mv/ħ`), and `electron_phase`: for an electron, v = 1 m/s, a = 1 mm,
  `m v a/ħ ∈ (8.63, 8.65)` rad (CODATA bar on `m_e` from `WikiPhysics.Basic`).
-/

namespace WikiPhysics.ProjectiveRepresentation

/-- 2×2 integer matrices `(a b; c d)`. -/
structure M2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

def M2.mul (p q : M2) : M2 :=
  ⟨p.a * q.a + p.b * q.c, p.a * q.b + p.b * q.d, p.c * q.a + p.d * q.c, p.c * q.b + p.d * q.d⟩

def M2.smul (s : ℤ) (p : M2) : M2 := ⟨s * p.a, s * p.b, s * p.c, s * p.d⟩

def I2 : M2 := ⟨1, 0, 0, 1⟩
def X : M2 := ⟨0, 1, 1, 0⟩
def Z : M2 := ⟨1, 0, 0, -1⟩

/-- The Klein four-group, written additively as `Bool × Bool`. -/
abbrev V4 := Bool × Bool

def op (g h : V4) : V4 := (xor g.1 h.1, xor g.2 h.2)

def pw (m : M2) : Bool → M2
  | false => I2
  | true => m

/-- `U(a, b) = Xᵃ Zᵇ`. -/
def U (g : V4) : M2 := (pw X g.1).mul (pw Z g.2)

/-- `c(g, h) = (−1)^{b_g a_h}`. -/
def cocycle (g h : V4) : ℤ := if g.2 && h.1 then -1 else 1

theorem XZ_anticommute : X.mul Z = M2.smul (-1) (Z.mul X) := by decide
theorem X_sq : X.mul X = I2 := by decide
theorem Z_sq : Z.mul Z = I2 := by decide

theorem projective_law : ∀ g h : V4, (U g).mul (U h) = M2.smul (cocycle g h) (U (op g h)) := by
  decide

theorem cocycle_condition : ∀ g h k : V4,
    cocycle g h * cocycle (op g h) k = cocycle h k * cocycle g (op h k) := by
  decide

theorem coboundary_symmetric (sg sh sgh : ℂ) : sg * sh / sgh = sh * sg / sgh := by ring

theorem klein_not_linearizable :
    ¬ ∃ s : V4 → ℂ, ∀ g h : V4, (cocycle g h : ℂ) = s g * s h / s (op g h) := by
  rintro ⟨s, hc⟩
  have a := hc (false, true) (true, false)
  have b := hc (true, false) (false, true)
  have hop1 : op (false, true) (true, false) = (true, true) := rfl
  have hop2 : op (true, false) (false, true) = (true, true) := rfl
  rw [hop1] at a
  rw [hop2] at b
  have ca : (cocycle (false, true) (true, false) : ℂ) = -1 := by simp [cocycle]
  have cb : (cocycle (true, false) (false, true) : ℂ) = 1 := by simp [cocycle]
  rw [ca] at a
  rw [cb] at b
  have hsym := coboundary_symmetric (s (false, true)) (s (true, false)) (s (true, true))
  rw [← a, ← b] at hsym
  norm_num at hsym

theorem spin_half_2pi : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (1 / 2))) = -1 := by
  have h : -(2 * (Real.pi : ℂ) * Complex.I * (1 / 2)) = -((Real.pi : ℂ) * Complex.I) := by ring
  rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem spin_half_4pi : Complex.exp (-(4 * (Real.pi : ℂ) * Complex.I * (1 / 2))) = 1 := by
  have h : -(4 * (Real.pi : ℂ) * Complex.I * (1 / 2)) = -(2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [h, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  norm_num

theorem galilean_phase (k a x : ℂ) :
    Complex.exp (Complex.I * k * x) =
      Complex.exp (Complex.I * k * a) * Complex.exp (Complex.I * k * (x - a)) := by
  rw [← Complex.exp_add]
  congr 1
  ring

theorem electron_phase :
    (8.63 : ℝ) < 2 * Real.pi * m_e * 1 * 1e-3 / h ∧ 2 * Real.pi * m_e * 1 * 1e-3 / h < 8.65 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨m1, m2⟩ := m_e_bar
  have hm := m_e_pos
  have hh : (0 : ℝ) < h := by unfold h; norm_num
  have a1 : (3.1415 : ℝ) * 9.1093837111e-31 ≤ Real.pi * m_e :=
    mul_le_mul p1.le m1 (by norm_num) Real.pi_pos.le
  have a2 : Real.pi * m_e ≤ (3.1416 : ℝ) * 9.1093837167e-31 :=
    mul_le_mul p2.le m2 hm.le (by norm_num)
  constructor
  · rw [lt_div_iff₀ hh]
    unfold h
    nlinarith
  · rw [div_lt_iff₀ hh]
    unfold h
    nlinarith

end WikiPhysics.ProjectiveRepresentation
