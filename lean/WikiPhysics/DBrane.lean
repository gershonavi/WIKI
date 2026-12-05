import WikiPhysics.Basic

/-!
# D-בריין — counting and dualities

* `N` coincident D-branes: open strings `[i j]` with ordered pairs `(i, j)` give `N²` massless
  vectors — the dimension of `U(N)`.
* A D`p`-brane in 9 space dimensions carries `9 − p` massless scalars (D3: 6, as in 𝒩 = 4 SYM);
  in the bosonic string, `25 − p`.
* T-duality: `(n/R)² + (wR/α')²` is invariant under `R ↦ α'/R`, `n ↔ w`.
* Bekenstein–Hawking: `4πG M²/(ħc) = A c³/(4Għ)` with `A = 4π(2GM/c²)²`.
* A string of tension `1/(2πα')` stretched over `L` has mass `L/(2πα')`.
-/

namespace WikiPhysics.DBrane
open WikiPhysics

/-- Number of Chan–Paton sectors = dimension of `U(N)`. -/
theorem sectors (N : ℕ) : Fintype.card (Fin N × Fin N) = N ^ 2 := by
  simp [Fintype.card_prod, sq]

/-- Transverse scalars on a D3-brane in type II string theory. -/
theorem d3_scalars : (9 : ℕ) - 3 = 6 := by norm_num

/-- T-duality of the closed-string mass formula. -/
theorem t_duality (n w R a : ℝ) (hR : R ≠ 0) (ha : a ≠ 0) :
    (n / R) ^ 2 + (w * R / a) ^ 2 = (w / (a / R)) ^ 2 + (n * (a / R) / a) ^ 2 := by
  field_simp <;> ring

/-- Self-dual radius: `R = α'/R` iff `R² = α'`. -/
theorem self_dual (R a : ℝ) (hR : R ≠ 0) : R = a / R ↔ R ^ 2 = a := by
  constructor
  · intro h; field_simp at h; linarith [h]
  · intro h; field_simp; linarith [h]

/-- Bekenstein–Hawking entropy two ways (in units of `k_B`). -/
theorem bekenstein (G M ħ c : ℝ) (hG : G ≠ 0) (hħ : ħ ≠ 0) (hc : c ≠ 0) :
    4 * Real.pi * G * M ^ 2 / (ħ * c) =
      (4 * Real.pi * (2 * G * M / c ^ 2) ^ 2) * c ^ 3 / (4 * G * ħ) := by
  field_simp <;> ring

/-- Mass of a stretched string: tension × length. -/
theorem stretched_mass (L a : ℝ) (ha : a ≠ 0) : (1 / (2 * Real.pi * a)) * L = L / (2 * Real.pi * a) := by
  ring

/-- Hawking temperature coefficient `ħc³/(8πG k_B) = h c³/(16π² G k_B)` (K·kg), with the measured
`G = 6.67430(15)·10⁻¹¹`. -/
axiom G_N : ℝ
axiom G_N_bar : (pm 6.67430e-11 0.00015e-11).mem G_N

noncomputable def hawkingCoeff : ℝ := h * c ^ 3 / (16 * Real.pi ^ 2 * G_N * kB)

theorem hawking_coeff : (1.226e23 : ℝ) < hawkingCoeff ∧ hawkingCoeff < (1.228e23 : ℝ) := by
  obtain ⟨g1, g2⟩ := G_N_bar
  simp only [pm] at g1 g2
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  have hG : 0 < G_N := by norm_num at g1; linarith
  have D1 : 9.869 * 6.67415e-11 < Real.pi ^ 2 * G_N := by
    have : (6.67415e-11 : ℝ) ≤ G_N := by norm_num at g1 ⊢; linarith
    nlinarith
  have D2 : Real.pi ^ 2 * G_N < 9.8697 * 6.67445e-11 := by
    have : G_N ≤ (6.67445e-11 : ℝ) := by norm_num at g2 ⊢; linarith
    nlinarith
  have hD : 0 < 16 * Real.pi ^ 2 * G_N * kB := by unfold kB; positivity
  unfold hawkingCoeff
  constructor
  · rw [lt_div_iff₀ hD]; unfold h c kB at *; nlinarith
  · rw [div_lt_iff₀ hD]; unfold h c kB at *; nlinarith

end WikiPhysics.DBrane
