import WikiPhysics.Basic

/-!
# Local hidden-variable theory (תאוריית משתנים חבויים מקומית)

* Bell's 1964 local model for one qubit reproduces ⟨σ·a⟩ = cos θ exactly.
* Any deterministic local assignment of ±1 outcomes gives |S| = 2 in CHSH,
  and every mixture of them |S| ≤ 2.
* The linear local model of the singlet saturates S = 2; quantum mechanics gives 2√2.
* Werner states ρ = p|ψ⁻⟩⟨ψ⁻| + (1−p)𝟙/4: the partial transpose has eigenvalue (1−3p)/4,
  so they are entangled for p > 1/3; CHSH is violated only for p > 1/√2.
* Weihs et al. (1998): S = 2.73 ± 0.02 excludes every local model; a Werner state with
  p = 0.965 falls inside the error bar.
-/

namespace WikiPhysics.LocalHiddenVariable

open Real

/-! ## Bell's model for one qubit -/

/-- λ uniform on [−½, ½]; x = cos θ. Probability of +1: for x ≥ 0 the event λ > −|x|/2,
for x < 0 its complement. -/
noncomputable def probPlus (x : ℝ) : ℝ := if 0 ≤ x then (1 + |x|) / 2 else (1 - |x|) / 2

theorem bell_model_prob (x : ℝ) : probPlus x = (1 + x) / 2 := by
  unfold probPlus
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h)]; ring

theorem bell_model_mean (x : ℝ) : probPlus x - (1 - probPlus x) = x := by
  rw [bell_model_prob]; ring

/-- Quantum mechanics: P(+) = cos²(θ/2) = (1 + cos θ)/2 — the same as the model. -/
theorem quantum_prob (θ : ℝ) : cos (θ / 2) ^ 2 = probPlus (cos θ) := by
  rw [bell_model_prob, Real.cos_sq]
  have : 2 * (θ / 2) = θ := by ring
  rw [this]; ring

/-! ## The CHSH bound for local models -/

theorem chsh_deterministic (a a' b b' : ℝ) (ha : a = 1 ∨ a = -1) (ha' : a' = 1 ∨ a' = -1)
    (hb : b = 1 ∨ b = -1) (hb' : b' = 1 ∨ b' = -1) :
    |a * b - a * b' + a' * b + a' * b'| = 2 := by
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hb' with rfl | rfl <;> norm_num

/-- Averaging over the hidden variable cannot leave the interval [−2, 2]. -/
theorem chsh_mixture {ι : Type*} (s : Finset ι) (w S : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) (hS : ∀ i ∈ s, |S i| ≤ 2) : |∑ i ∈ s, w i * S i| ≤ 2 := by
  calc |∑ i ∈ s, w i * S i| ≤ ∑ i ∈ s, |w i * S i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, w i * 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (hS i hi) (hw i hi)
    _ = 2 := by rw [← Finset.sum_mul, h1, one_mul]

/-- The simplest local model of the singlet (hidden direction on a circle). -/
noncomputable def Elin (θ : ℝ) : ℝ := -1 + 2 * θ / π

theorem Elin_agrees : Elin 0 = -cos 0 ∧ Elin (π / 2) = -cos (π / 2) ∧ Elin π = -cos π := by
  have hπ := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩ <;> simp [Elin] <;> field_simp <;> ring

/-- The local model saturates the bound at the CHSH angles (45°, 135°, 45°, 45°). -/
theorem Elin_chsh : Elin (π / 4) - Elin (3 * π / 4) + Elin (π / 4) + Elin (π / 4) = -2 := by
  have hπ := Real.pi_ne_zero
  simp only [Elin]; field_simp; ring

theorem quantum_chsh :
    -cos (π / 4) + cos (3 * π / 4) - cos (π / 4) - cos (π / 4) = -2 * √2 := by
  have h : 3 * π / 4 = π - π / 4 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]; ring

theorem tsirelson_exceeds_local : (2 : ℝ) < 2 * √2 := by
  have : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-! ## Werner states, in the basis 00, 01, 10, 11 -/

/-- √2·|ψ⁻⟩ = |01⟩ − |10⟩. -/
def psi : Fin 2 × Fin 2 → ℝ := fun x =>
  if x = (0, 1) then 1 else if x = (1, 0) then -1 else 0

/-- ρ = p|ψ⁻⟩⟨ψ⁻| + (1 − p)𝟙/4. -/
noncomputable def werner (p : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun x y => p / 2 * psi x * psi y + (1 - p) / 4 * (if x = y then 1 else 0)

/-- Partial transpose on the second qubit. -/
def ptB (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun x y => M (x.1, y.2) (y.1, x.2)

/-- |00⟩ + |11⟩. -/
def phi : Fin 2 × Fin 2 → ℝ := fun x => if x = (0, 0) then 1 else if x = (1, 1) then 1 else 0

theorem werner_singlet_eig (p : ℝ) :
    Matrix.mulVec (werner p) psi = ((1 + 3 * p) / 4) • psi := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [werner, psi, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

theorem werner_pt_eig (p : ℝ) :
    Matrix.mulVec (ptB (werner p)) phi = ((1 - 3 * p) / 4) • phi := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [ptB, werner, psi, phi, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> ring

/-- The negative eigenvalue appears exactly for p > 1/3 (Peres–Horodecki). -/
theorem werner_entangled_iff (p : ℝ) : (1 - 3 * p) / 4 < 0 ↔ 1 / 3 < p := by
  constructor <;> intro h <;> linarith

/-- CHSH value of a Werner state at the optimal angles. -/
noncomputable def S (p : ℝ) : ℝ := 2 * √2 * p

theorem werner_violates (p : ℝ) (hp : 0.7072 ≤ p) : 2 < S p := by
  have : (1.4142 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold S; nlinarith

theorem werner_no_violation (p : ℝ) (h0 : 0 ≤ p) (hp : p ≤ 0.7071) : S p ≤ 2 := by
  have : √2 < (1.41422 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold S; nlinarith [Real.sqrt_nonneg 2]

/-! ## Experiment: Weihs, Jennewein, Simon, Weinfurter, Zeilinger, PRL 81, 5039 (1998) -/

axiom weihsS : ℝ
axiom weihsS_bar : (pm 2.73 0.02).mem weihsS

/-- Every value in the error bar exceeds the local bound 2. -/
theorem local_models_excluded : 2 < weihsS := by
  have := weihsS_bar.1; norm_num at this; linarith

/-- … and stays below Tsirelson's bound 2√2. -/
theorem below_tsirelson : weihsS < 2 * √2 := by
  have h := weihsS_bar.2
  have : (1.4142 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  norm_num at h; linarith

/-- A Werner state with p = 0.965 reproduces the measured value. -/
theorem werner_within_error_bar : (pm 2.73 0.02).mem (S 0.965) := by
  have h1 : (1.4142 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 < (1.4143 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> unfold S <;> norm_num <;> nlinarith

end WikiPhysics.LocalHiddenVariable
