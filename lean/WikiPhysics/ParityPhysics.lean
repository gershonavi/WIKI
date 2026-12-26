import WikiPhysics.Basic

/-!
# Parity (זוגיות (פיזיקה))

Checks of the derivations and worked numbers in the article.

Exact (no data):
* `parity_det_3d`, `inversion_det_2d`: the 3-d inversion matrix has determinant −1,
  the 2-d one has determinant +1 (so in 2-d inversion is a rotation by π);
* `cross_inv`: under `r ↦ −r`, `p ↦ −p` the cross product `r × p` is unchanged
  (angular momentum is an axial vector); `cross_example`: `(1,2,0) × (0,0,3) = (6,−3,0)`;
* `helicity_flips`: the dot product of an axial vector with a polar vector changes sign
  (helicity `s·p` is a pseudoscalar);
* `eigen_pm_one`: `λ² = 1` forces `λ = ±1` (eigenvalues of an operator with `P² = 1`);
* `odd_integral_zero`: the integral of an odd function over `[−a, a]` vanishes, and
  `dipole_even_even`, `dipole_odd_odd`: a dipole matrix element `∫ f x g` between two
  states of the same parity vanishes (Laporte rule, one dimension);
* `y10_odd`, `y11_odd`, `y20_even`: under `θ ↦ π − θ`, `φ ↦ φ + π` the angular factors
  `cos θ`, `sin θ cos φ` change sign and `3cos²θ − 1` does not (`(−1)^ℓ`);
* `osc_psi2_even`, `osc_psi3_odd`: the oscillator states `(2x²−1)e^{−x²/2}` and
  `(2x³−3x)e^{−x²/2}` are even and odd;
* `nn_only_3P1`: two neutrons with `J = 1` must be in `L = 1, S = 1` (³P₁), among
  `L < 10`, `S < 2`; with `pion_parity` this gives intrinsic pion parity −1;
* `wu_beta_sq`: an electron of 0.2 MeV kinetic energy has `β² ∈ (0.483, 0.484)`.

Experiment (one axiom):
* `R_exp`: the measured branching ratio `Γ(π→eν)/Γ(π→μν)`. The PDG average is
  `(1.2327 ± 0.0023)×10⁻⁴` (value quoted from memory). The bar used here,
  `[1.225, 1.240]×10⁻⁴`, is **ours**: about three standard deviations wide on each side.
* `R_tree` is the tree-level V−A prediction `(mₑ/m_μ)²((m_π²−mₑ²)/(m_π²−m_μ²))²`
  with masses rounded to `0.511, 105.658, 139.570` MeV. `R_tree_value`: it lies in
  `(1.283, 1.284)×10⁻⁴`. `R_tree_outside_error_bar`: it is *outside* the bar, because the
  radiative correction (about −3.8 %, from the literature, not derived here) is missing;
  `R_tree_within_five_percent`: it agrees with the measurement to better than 5 %.
* `no_helicity_suppression_excluded`: a coupling without helicity suppression would give
  `((m_π²−mₑ²)/(m_π²−m_μ²))² > 5.48`, more than 10⁴ times the measured ratio.
-/

namespace WikiPhysics.ParityPhysics

noncomputable section

theorem parity_det_3d : (Matrix.diagonal (fun _ : Fin 3 => (-1 : ℝ))).det = -1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num

theorem inversion_det_2d : !![(-1 : ℝ), 0; 0, -1].det = 1 := by
  norm_num [Matrix.det_fin_two]

/-- Cross product of two triples. -/
def cross (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- Spatial inversion of a polar vector. -/
def inv (a : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-a.1, -a.2.1, -a.2.2)

/-- Dot product. -/
def dot (a b : ℝ × ℝ × ℝ) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

theorem cross_inv (a b : ℝ × ℝ × ℝ) : cross (inv a) (inv b) = cross a b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [cross, inv, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem cross_example : cross (1, 2, 0) (0, 0, 3) = (6, -3, 0) := by
  norm_num [cross]

theorem helicity_flips (s p : ℝ × ℝ × ℝ) : dot s (inv p) = - dot s p := by
  obtain ⟨s1, s2, s3⟩ := s
  obtain ⟨p1, p2, p3⟩ := p
  simp only [dot, inv]
  ring

theorem eigen_pm_one (l : ℝ) (h : l ^ 2 = 1) : l = 1 ∨ l = -1 := by
  have h2 : (l - 1) * (l + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; linarith
  · right; linarith

theorem odd_integral_zero (F : ℝ → ℝ) (hF : ∀ x, F (-x) = - F x) (a : ℝ) :
    ∫ x in (-a)..a, F x = 0 := by
  have h1 : ∫ x in (-a)..a, F (-x) = ∫ x in (-a)..(-(-a)), F x :=
    intervalIntegral.integral_comp_neg (fun x => F x)
  have h2 : ∫ x in (-a)..a, F (-x) = - ∫ x in (-a)..a, F x := by
    simp only [hF]
    exact intervalIntegral.integral_neg
  rw [neg_neg] at h1
  linarith

theorem dipole_even_even (f g : ℝ → ℝ) (hf : ∀ x, f (-x) = f x) (hg : ∀ x, g (-x) = g x)
    (a : ℝ) : ∫ x in (-a)..a, f x * x * g x = 0 :=
  odd_integral_zero (fun x => f x * x * g x) (by intro x; simp only [hf, hg]; ring) a

theorem dipole_odd_odd (f g : ℝ → ℝ) (hf : ∀ x, f (-x) = - f x) (hg : ∀ x, g (-x) = - g x)
    (a : ℝ) : ∫ x in (-a)..a, f x * x * g x = 0 :=
  odd_integral_zero (fun x => f x * x * g x) (by intro x; simp only [hf, hg]; ring) a

theorem y10_odd (θ : ℝ) : Real.cos (Real.pi - θ) = - Real.cos θ := Real.cos_pi_sub θ

theorem y11_odd (θ φ : ℝ) :
    Real.sin (Real.pi - θ) * Real.cos (φ + Real.pi) = - (Real.sin θ * Real.cos φ) := by
  rw [Real.sin_pi_sub, Real.cos_add_pi]; ring

theorem y20_even (θ : ℝ) :
    3 * Real.cos (Real.pi - θ) ^ 2 - 1 = 3 * Real.cos θ ^ 2 - 1 := by
  rw [Real.cos_pi_sub]; ring

theorem osc_psi2_even (x : ℝ) :
    (2 * (-x) ^ 2 - 1) * Real.exp (-(-x) ^ 2 / 2) = (2 * x ^ 2 - 1) * Real.exp (-x ^ 2 / 2) := by
  rw [neg_sq]

theorem osc_psi3_odd (x : ℝ) :
    (2 * (-x) ^ 3 - 3 * (-x)) * Real.exp (-(-x) ^ 2 / 2)
      = - ((2 * x ^ 3 - 3 * x) * Real.exp (-x ^ 2 / 2)) := by
  rw [neg_sq]; ring

/-- Two identical fermions (neutrons) with orbital `L`, spin `S`, total `J = 1`:
antisymmetry needs `L + S` even, and `J = 1` needs `|L − S| ≤ 1 ≤ L + S`. -/
def nnAllowed (L S : ℕ) : Bool :=
  (L + S) % 2 == 0 && decide ((if S ≤ L then L - S else S - L) ≤ 1) && decide (1 ≤ L + S)

theorem nn_only_3P1 : ∀ L, L < 10 → ∀ S, S < 2 → nnAllowed L S = true → L = 1 ∧ S = 1 := by
  decide

/-- Parity bookkeeping of `π⁻ + d → n + n` from an `s` orbit: `P_π · P_d · (−1)⁰ = P_n² (−1)¹`. -/
theorem pion_parity (Pπ : ℤ) (h : Pπ * 1 * (-1) ^ 0 = 1 * 1 * (-1) ^ 1) : Pπ = -1 := by
  norm_num at h; exact h

theorem tau_theta : ((-1 : ℤ) ^ 2 = 1) ∧ ((-1 : ℤ) ^ 3 = -1) := by norm_num

theorem wu_beta_sq :
    (0.483 : ℝ) < 1 - 1 / (1 + 0.2 / 0.511) ^ 2 ∧ 1 - 1 / (1 + 0.2 / 0.511) ^ 2 < (0.484 : ℝ) := by
  norm_num

def me : ℝ := 0.511
def mmu : ℝ := 105.658
def mpi : ℝ := 139.570

/-- Tree-level V−A ratio Γ(π→eν)/Γ(π→μν). -/
def R_tree : ℝ := (me / mmu) ^ 2 * ((mpi ^ 2 - me ^ 2) / (mpi ^ 2 - mmu ^ 2)) ^ 2

/-- The same ratio without helicity suppression (phase-space factor only). -/
def R_nosup : ℝ := ((mpi ^ 2 - me ^ 2) / (mpi ^ 2 - mmu ^ 2)) ^ 2

theorem R_tree_value : (1.283e-4 : ℝ) < R_tree ∧ R_tree < 1.284e-4 := by
  unfold R_tree me mmu mpi; norm_num

theorem R_nosup_value : (5.48 : ℝ) < R_nosup := by
  unfold R_nosup me mpi mmu; norm_num

/-- Measured Γ(π→eν)/Γ(π→μν). -/
axiom R_exp : ℝ
/-- Our bar, about ±3σ around the PDG average (1.2327 ± 0.0023)×10⁻⁴. -/
axiom R_exp_bar : (1.225e-4 : ℝ) ≤ R_exp ∧ R_exp ≤ 1.240e-4

theorem R_tree_outside_error_bar : R_exp < R_tree := by
  have := R_tree_value; have := R_exp_bar; linarith

theorem R_tree_within_five_percent : |R_tree - R_exp| < 0.05 * R_exp := by
  have h1 := R_tree_value; have h2 := R_exp_bar
  rw [abs_lt]; constructor <;> linarith

theorem no_helicity_suppression_excluded : 10000 * R_exp < R_nosup := by
  have := R_nosup_value; have := R_exp_bar; linarith

end

end WikiPhysics.ParityPhysics
