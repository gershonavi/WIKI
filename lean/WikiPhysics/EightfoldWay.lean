import WikiPhysics.Basic

/-!
# The eightfold way

Checks for the Hebrew article "הדרך שמונת השבילים":

* Gell-Mann–Nishijima: `Q = I₃ + (B + S)/2` for every member of the baryon octet and decuplet
  and the meson octet;
* dimensions of SU(3) irreps `(p+1)(q+1)(p+q+2)/2`: 1, 3, 8, 10, and
  `3·3 = 8 + 1`, `3·3·3 = 10 + 8 + 8 + 1`;
* a flavour rotation `A` exchanging u and d is unitary (orthogonal) with determinant 1;
* the decuplet's equal spacing predicts the Ω⁻ to within 1% of its measured mass;
* the Gell-Mann–Okubo formula for the baryon octet holds to within 0.6%.
-/

namespace WikiPhysics.EightfoldWay

open WikiPhysics

/-- Gell-Mann–Nishijima charge. -/
def Q (I3 B S : ℚ) : ℚ := I3 + (B + S) / 2

/-- Baryon octet: `p, n, Σ⁺, Σ⁰, Λ, Σ⁻, Ξ⁰, Ξ⁻`. -/
theorem octet_charges :
    Q (1/2) 1 0 = 1 ∧ Q (-1/2) 1 0 = 0 ∧ Q 1 1 (-1) = 1 ∧ Q 0 1 (-1) = 0 ∧
    Q (-1) 1 (-1) = -1 ∧ Q (1/2) 1 (-2) = 0 ∧ Q (-1/2) 1 (-2) = -1 := by
  unfold Q; norm_num

/-- Baryon decuplet: `Δ⁺⁺ … Ω⁻`. -/
theorem decuplet_charges :
    Q (3/2) 1 0 = 2 ∧ Q (1/2) 1 0 = 1 ∧ Q (-1/2) 1 0 = 0 ∧ Q (-3/2) 1 0 = -1 ∧
    Q 1 1 (-1) = 1 ∧ Q 0 1 (-1) = 0 ∧ Q (-1) 1 (-1) = -1 ∧
    Q (1/2) 1 (-2) = 0 ∧ Q (-1/2) 1 (-2) = -1 ∧ Q 0 1 (-3) = -1 := by
  unfold Q; norm_num

/-- Pseudoscalar meson octet (`B = 0`): `K⁺, K⁰, π⁺, π⁰, π⁻, K⁻, K̄⁰`. -/
theorem meson_charges :
    Q (1/2) 0 1 = 1 ∧ Q (-1/2) 0 1 = 0 ∧ Q 1 0 0 = 1 ∧ Q 0 0 0 = 0 ∧ Q (-1) 0 0 = -1 ∧
    Q (-1/2) 0 (-1) = -1 ∧ Q (1/2) 0 (-1) = 0 := by
  unfold Q; norm_num

/-- Quarks: `u = (1/2, 1/3, 0)`, `d = (-1/2, 1/3, 0)`, `s = (0, 1/3, -1)` have charges
`2/3, -1/3, -1/3`. -/
theorem quark_charges : Q (1/2) (1/3) 0 = 2/3 ∧ Q (-1/2) (1/3) 0 = -1/3 ∧ Q 0 (1/3) (-1) = -1/3 := by
  unfold Q; norm_num

/-- Dimension of the SU(3) irrep with Dynkin labels `(p, q)`. -/
def dim (p q : ℕ) : ℕ := (p + 1) * (q + 1) * (p + q + 2) / 2

theorem dims : dim 0 0 = 1 ∧ dim 1 0 = 3 ∧ dim 0 1 = 3 ∧ dim 1 1 = 8 ∧ dim 3 0 = 10 := by
  unfold dim; norm_num

/-- `3 ⊗ 3̄ = 8 ⊕ 1` and `3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1` (dimension count). -/
theorem products : dim 1 0 * dim 0 1 = dim 1 1 + dim 0 0 ∧
    dim 1 0 ^ 3 = dim 3 0 + dim 1 1 + dim 1 1 + dim 0 0 := by
  unfold dim; norm_num

/-- The flavour rotation exchanging `u` and `d` (up to a sign). -/
def A : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, 0; 0, 0, 1]

theorem A_det : A.det = 1 := by
  rw [Matrix.det_fin_three]; simp [A] <;> norm_num

theorem A_orth : A * A.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply] <;> norm_num

/-- Measured (isospin-averaged) decuplet masses in MeV. -/
axiom mSigStar : ℝ
axiom mXiStar : ℝ
axiom mOmega : ℝ
axiom mSigStar_bar : (pm 1384.6 1.0).mem mSigStar
axiom mXiStar_bar : (pm 1533.4 1.0).mem mXiStar
axiom mOmega_bar : (pm 1672.45 0.29).mem mOmega

/-- Equal spacing: `m_Ω ≈ 2 m_Ξ* - m_Σ*`, correct to better than 1%. -/
theorem omega_prediction : |mOmega - (2 * mXiStar - mSigStar)| < 0.01 * mOmega := by
  obtain ⟨a1, a2⟩ := mSigStar_bar
  obtain ⟨b1, b2⟩ := mXiStar_bar
  obtain ⟨c1, c2⟩ := mOmega_bar
  simp only [pm] at a1 a2 b1 b2 c1 c2
  rw [abs_lt]; constructor <;> linarith

/-- Measured (isospin-averaged) octet masses in MeV. -/
axiom mN : ℝ
axiom mLam : ℝ
axiom mSig : ℝ
axiom mXi : ℝ
axiom mN_bar : (pm 938.92 0.01).mem mN
axiom mLam_bar : (pm 1115.683 0.006).mem mLam
axiom mSig_bar : (pm 1193.15 0.10).mem mSig
axiom mXi_bar : (pm 1318.29 0.20).mem mXi

/-- Gell-Mann–Okubo: `2(m_N + m_Ξ) = 3 m_Λ + m_Σ`, satisfied to within 0.6%. -/
theorem gmo_octet : |2 * (mN + mXi) - (3 * mLam + mSig)| < 0.006 * (3 * mLam + mSig) := by
  obtain ⟨a1, a2⟩ := mN_bar
  obtain ⟨b1, b2⟩ := mLam_bar
  obtain ⟨c1, c2⟩ := mSig_bar
  obtain ⟨d1, d2⟩ := mXi_bar
  simp only [pm] at a1 a2 b1 b2 c1 c2 d1 d2
  rw [abs_lt]; constructor <;> linarith

/-- Okubo's mass operator `M = a + bY + c[I(I+1) - Y²/4]` on the octet
(`N: Y=1, I=1/2`; `Ξ: Y=-1, I=1/2`; `Σ: Y=0, I=1`; `Λ: Y=0, I=0`) gives the GMO relation. -/
theorem gmo_derivation (a b c : ℝ) :
    let mN := a + b + c * ((1/2) * (3/2) - 1/4)
    let mXi := a - b + c * ((1/2) * (3/2) - 1/4)
    let mSig := a + c * (1 * 2 - 0)
    let mLam := a + c * (0 - 0)
    2 * (mN + mXi) = 3 * mLam + mSig := by
  intro mN mXi mSig mLam
  simp only [mN, mXi, mSig, mLam]; ring

/-- In the decuplet `I = 1 + Y/2`, so `I(I+1) - Y²/4 = 2 + 3Y/2` is linear in `Y`:
the masses are equally spaced. -/
theorem decuplet_linear (Y : ℝ) : (1 + Y / 2) * ((1 + Y / 2) + 1) - Y ^ 2 / 4 = 2 + 3 * Y / 2 := by
  ring

end WikiPhysics.EightfoldWay
