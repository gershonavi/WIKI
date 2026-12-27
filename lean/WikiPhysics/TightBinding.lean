import WikiPhysics.Basic

/-!
# Tight binding (מודל הקשר ההדוק)

* Two atoms with overlap: `E = (ε ∓ t)/(1 ± S)` solve the secular equation.
* Chain: the site equation with `c_n = cos(k n)` gives `E = ε − 2t cos k` (addition theorem).
* The band lies between `ε − 2t` and `ε + 2t`; group velocity as the derivative.
* Benzene: levels at `±2t, ±t` and the delocalisation energy `2t`.
* Graphene: `1 + 2 cos(2π/3) = 0` at the corner K.
* Alternating chain: `t₁² + t₂² + 2t₁t₂ cos k ≥ (t₁ − t₂)²` for `t₁t₂ ≥ 0`.
* Slater–Koster weights; two-site Hubbard ground state.

**Experimental axiom**: the Fermi velocity of graphene, (1.0 ± 0.1)·10⁶ m/s (value from memory;
the bar is **ours**, covering the spread between substrates). `graphene_within_error_bar` proves that
`√3 a t/2ħ` with `a = 0.246 nm`, `t = 2.8 eV` lies inside. The hopping 2.8 eV is itself a fitted number,
so this is a consistency check and not an independent prediction.
Not checked: Bloch's theorem, Wannier functions.
-/

namespace WikiPhysics.TightBinding

open Real

noncomputable section

theorem bonding (ε t S : ℝ) (h : 1 + S ≠ 0) :
    (ε - (ε - t) / (1 + S)) ^ 2 = (t + (ε - t) / (1 + S) * S) ^ 2 := by
  have : ε - (ε - t) / (1 + S) = t + (ε - t) / (1 + S) * S := by field_simp; ring
  rw [this]
theorem antibonding (ε t S : ℝ) (h : 1 - S ≠ 0) :
    (ε - (ε + t) / (1 - S)) ^ 2 = (t + (ε + t) / (1 - S) * S) ^ 2 := by
  have : ε - (ε + t) / (1 - S) = -(t + (ε + t) / (1 - S) * S) := by field_simp; ring
  rw [this, neg_sq]
theorem dimer_numbers : |-(1 : ℝ) / 1.1 + 0.909| < 0.001 ∧ |(1 : ℝ) / 0.9 - 1.111| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

def E (ε t k : ℝ) : ℝ := ε - 2 * t * cos k

theorem chain (ε t k n : ℝ) :
    ε * cos (k * n) - t * (cos (k * n + k) + cos (k * n - k)) = E ε t k * cos (k * n) := by
  unfold E; rw [Real.cos_add, Real.cos_sub]; ring

theorem band_edges (ε t k : ℝ) (ht : 0 ≤ t) : ε - 2 * t ≤ E ε t k ∧ E ε t k ≤ ε + 2 * t := by
  have h1 := Real.cos_le_one k
  have h2 := Real.neg_one_le_cos k
  unfold E; constructor <;> nlinarith

theorem velocity (ε t k : ℝ) : HasDerivAt (E ε t) (2 * t * sin k) k := by
  have h := ((Real.hasDerivAt_cos k).const_mul (2 * t)).const_sub ε
  have e1 : 2 * t * sin k = -(2 * t * -sin k) := by ring
  rw [e1]; exact h

/-! ## Rings and graphene -/

theorem cos_60 : cos (π / 3) = 1 / 2 := Real.cos_pi_div_three
theorem benzene_second (ε t : ℝ) : E ε t (π / 3) = ε - t := by unfold E; rw [cos_60]; ring
theorem benzene_top (ε t : ℝ) : E ε t π = ε + 2 * t := by unfold E; rw [Real.cos_pi]; ring
theorem delocalisation (t : ℝ) : 6 * (-t) - (2 * (-2 * t) + 4 * (-t)) = 2 * t := by ring

theorem dirac_point : 1 + 2 * cos (2 * π / 3) = 0 := by
  have : 2 * π / 3 = π - π / 3 := by ring
  rw [this, Real.cos_pi_sub, cos_60]; norm_num

theorem half_filling (x : ℝ) : cos x + cos (π - x) = 0 := by rw [Real.cos_pi_sub]; ring

theorem gap (t1 t2 k : ℝ) (h : 0 ≤ t1 * t2) :
    (t1 - t2) ^ 2 ≤ t1 ^ 2 + t2 ^ 2 + 2 * t1 * t2 * cos k := by
  have h2 := Real.neg_one_le_cos k
  nlinarith
theorem polyacetylene : 2 * ((2.85 : ℝ) - 2.15) = 1.4 := by norm_num

theorem effective_mass : |((1.0546e-34 : ℝ) ^ 2 / (2 * 1.602e-19 * (0.3e-9) ^ 2)) / 9.109e-31 - 0.42| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num

/-! ## Graphene velocity -/

axiom vF : ℝ
axiom vF_bar : (pm 1.0e6 0.1e6).mem vF

def vTB : ℝ := √3 * 0.246e-9 * (2.8 * 1.602177e-19) / (2 * 1.0545718e-34)

theorem graphene_within_error_bar : (pm 1.0e6 0.1e6).mem vTB := by
  have a : (1.7320 : ℝ) < √3 := by apply Real.lt_sqrt_of_sq_lt; norm_num
  have b : √3 < (1.7321 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold vTB
  generalize √3 = s at a b ⊢
  constructor
  · show (1.0e6 : ℝ) - 0.1e6 ≤ _
    rw [le_div_iff₀ (by norm_num)]; norm_num at a ⊢; linarith
  · show _ ≤ (1.0e6 : ℝ) + 0.1e6
    rw [div_le_iff₀ (by norm_num)]; norm_num at b ⊢; linarith

/-! ## Slater–Koster and Hubbard -/

theorem sk_111 (Vs Vp : ℝ) : (1 / 3) * Vs + (1 - 1 / 3) * Vp = Vs / 3 + 2 / 3 * Vp := by ring

/-- the singlet of the two-site Hubbard model satisfies `E (E − U) = 4t²` -/
theorem hubbard_dimer (U t : ℝ) :
    let E0 := (U - √(U ^ 2 + 16 * t ^ 2)) / 2
    E0 * (E0 - U) = 4 * t ^ 2 := by
  intro E0
  have h : √(U ^ 2 + 16 * t ^ 2) ^ 2 = U ^ 2 + 16 * t ^ 2 := Real.sq_sqrt (by positivity)
  show (U - √(U ^ 2 + 16 * t ^ 2)) / 2 * ((U - √(U ^ 2 + 16 * t ^ 2)) / 2 - U) = 4 * t ^ 2
  nlinarith

end

end WikiPhysics.TightBinding
