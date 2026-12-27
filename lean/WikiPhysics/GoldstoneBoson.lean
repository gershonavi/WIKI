import WikiPhysics.Basic

/-!
# Goldstone boson — בוזון גולדסטון

**Experimental axiom (published bar, PDG).** `Mpi0`: the neutral pion mass, 134.9768 ± 0.0005 MeV.
**Lattice inputs (published bars, FLAG Review 2021, N_f = 2+1).** `S3` = Σ^{1/3} = 272(5) MeV,
`rF` = F_π/F = 1.062(7), `mud` = 3.381(40) MeV. These are axioms with intervals as well. F_π = 92.1 MeV is an
input treated as exact.

* `gmor_window`: for all values inside the FLAG bars, `M² = 2 m_ud Σ/F²` lies between 129² and 140.1² MeV²;
* `pion_within_error_bar`: the measured M² lies inside the same window. The window is several per cent
  wide, and the neglected next-to-leading order is of similar size, so this is a consistency test at that level.

Exact algebra:
* `hessian_diag`, `hessian_off`: the mass matrix of `λ/4 (x² + y² − v²)²` at `(v, 0)` is `diag(2λv², 0)`, through
  explicit partial derivatives; `count_ON`: N(N−1)/2 − (N−1)(N−2)/2 = N − 1;
* `classical_goldstone`: if `M²` is the derivative matrix, `Σᵢ Mⱼᵢ (Tφ)ᵢ = 0` at a stationary point;
* `adler_zero`: contact + exchange = −2λ s/(s − m²) with m² = 2λv², which vanishes at s = 0;
* `tilted_mass`: the pseudo-Goldstone mass squared is ε/u;
* `type_B`: the dispersion relation solves aω² − cω − bk² = 0; `type_A` is the case c = 0;
* `electroweak_count`, `watanabe_murayama_examples`: counting.

**Not checked:** the quantum theorem itself, the Mermin–Wagner integral, and the derivation of the GMOR relation.
-/

namespace WikiPhysics.GoldstoneBoson

open Real

noncomputable section

axiom Mpi0 : ℝ
axiom Mpi0_bar : (pm 134.9768 0.0005).mem Mpi0
axiom S3 : ℝ
axiom S3_bar : (pm 272 5).mem S3
axiom rF : ℝ
axiom rF_bar : (pm 1.062 0.007).mem rF
axiom mud : ℝ
axiom mud_bar : (pm 3.381 0.040).mem mud

/-- Leading-order pion mass squared, `2 m Σ (F_π/F)²/F_π²`. -/
def M2 : ℝ := 2 * mud * S3 ^ 3 * rF ^ 2 / 92.1 ^ 2

theorem gmor_window : (129 : ℝ) ^ 2 < M2 ∧ M2 < (140.1 : ℝ) ^ 2 := by
  obtain ⟨s1, s2⟩ := S3_bar
  obtain ⟨r1, r2⟩ := rF_bar
  obtain ⟨m1, m2⟩ := mud_bar
  have s1' : (267 : ℝ) ≤ S3 := by linarith
  have s2' : S3 ≤ (277 : ℝ) := by linarith
  have r1' : (1.055 : ℝ) ≤ rF := by linarith
  have r2' : rF ≤ (1.069 : ℝ) := by linarith
  have m1' : (3.341 : ℝ) ≤ mud := by linarith
  have m2' : mud ≤ (3.421 : ℝ) := by linarith
  have hs : (0 : ℝ) ≤ S3 := by linarith
  have hr : (0 : ℝ) ≤ rF := by linarith
  have hm : (0 : ℝ) ≤ mud := by linarith
  have cs1 : (267 : ℝ) ^ 3 ≤ S3 ^ 3 := pow_le_pow_left₀ (by norm_num) s1' 3
  have cs2 : S3 ^ 3 ≤ (277 : ℝ) ^ 3 := pow_le_pow_left₀ hs s2' 3
  have cr1 : (1.055 : ℝ) ^ 2 ≤ rF ^ 2 := pow_le_pow_left₀ (by norm_num) r1' 2
  have cr2 : rF ^ 2 ≤ (1.069 : ℝ) ^ 2 := pow_le_pow_left₀ hr r2' 2
  have lo : (2 * 3.341 * 267 ^ 3) * 1.055 ^ 2 ≤ 2 * mud * S3 ^ 3 * rF ^ 2 := by
    have a : (2 * 3.341 : ℝ) * 267 ^ 3 ≤ 2 * mud * S3 ^ 3 :=
      mul_le_mul (by linarith) cs1 (by norm_num) (by linarith)
    exact mul_le_mul a cr1 (by norm_num) (by positivity)
  have up : 2 * mud * S3 ^ 3 * rF ^ 2 ≤ (2 * 3.421 * 277 ^ 3) * 1.069 ^ 2 := by
    have a : 2 * mud * S3 ^ 3 ≤ (2 * 3.421 : ℝ) * 277 ^ 3 :=
      mul_le_mul (by linarith) cs2 (by positivity) (by norm_num)
    exact mul_le_mul a cr2 (by positivity) (by norm_num)
  unfold M2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    refine lt_of_lt_of_le ?_ lo
    norm_num
  · rw [div_lt_iff₀ (by norm_num)]
    refine lt_of_le_of_lt up ?_
    norm_num

theorem pion_within_error_bar : (129 : ℝ) < Mpi0 ∧ Mpi0 < 140.1 ∧
    |Mpi0 ^ 2 - M2| < 140.1 ^ 2 - 129 ^ 2 := by
  obtain ⟨h1, h2⟩ := Mpi0_bar
  obtain ⟨g1, g2⟩ := gmor_window
  have a : (129 : ℝ) < Mpi0 := by linarith
  have b : Mpi0 < 140.1 := by linarith
  have c1 : (129 : ℝ) ^ 2 < Mpi0 ^ 2 := by nlinarith
  have c2 : Mpi0 ^ 2 < (140.1 : ℝ) ^ 2 := by nlinarith
  refine ⟨a, b, ?_⟩
  rw [abs_lt]
  constructor <;> linarith

/-! ## Mexican hat -/

/-- First and second derivatives along φ₁ and φ₂. -/
theorem hessian_diag (l v x y : ℝ) :
    HasDerivAt (fun s => l * (s ^ 2 + y ^ 2 - v ^ 2) * s) (l * (3 * x ^ 2 + y ^ 2 - v ^ 2)) x := by
  have h1 : HasDerivAt (fun s : ℝ => l * (s ^ 2 + y ^ 2 - v ^ 2)) (l * (2 * x)) x := by
    have h := (((hasDerivAt_pow 2 x).add_const (y ^ 2)).sub_const (v ^ 2)).const_mul l
    refine h.congr_deriv ?_
    norm_num
  refine (h1.mul (hasDerivAt_id x)).congr_deriv ?_
  simp only [id]
  ring

theorem hessian_off (l v x y : ℝ) :
    HasDerivAt (fun s => l * (x ^ 2 + s ^ 2 - v ^ 2) * x) (2 * l * x * y) y := by
  have h := ((((hasDerivAt_pow 2 y).const_add (x ^ 2)).sub_const (v ^ 2)).const_mul l).mul_const x
  refine h.congr_deriv ?_
  norm_num; ring

/-- At the vacuum `(v, 0)`: radial mass² `2λv²`, tangential mass² `0`, no mixing. -/
theorem masses (l v : ℝ) :
    l * (3 * v ^ 2 + 0 ^ 2 - v ^ 2) = 2 * l * v ^ 2 ∧ l * (3 * (0 : ℝ) ^ 2 + v ^ 2 - v ^ 2) = 0 ∧
    2 * l * v * 0 = 0 := by
  refine ⟨by ring, by ring, by ring⟩

theorem higgs_example : (124.9 : ℝ) ^ 2 < 2 * 0.129 * 246 ^ 2 ∧ 2 * 0.129 * 246 ^ 2 < (125 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem count_ON (N : ℝ) : N * (N - 1) / 2 - (N - 1) * (N - 2) / 2 = N - 1 := by ring

theorem classical_goldstone {n : ℕ} (M : Fin n → Fin n → ℝ) (dV Tphi : Fin n → ℝ) (T : Fin n → Fin n → ℝ)
    (inv : ∀ j, ∑ i, M j i * Tphi i + ∑ i, dV i * T i j = 0) (vac : ∀ i, dV i = 0) :
    ∀ j, ∑ i, M j i * Tphi i = 0 := by
  intro j
  have h := inv j
  simpa [vac] using h

theorem adler_zero (l v s : ℝ) (h : s - 2 * l * v ^ 2 ≠ 0) :
    -(2 * l) - (2 * l * v) ^ 2 / (s - 2 * l * v ^ 2) = -(2 * l) * (s / (s - 2 * l * v ^ 2)) := by
  have e : -(2 * l) = -(2 * l) * ((s - 2 * l * v ^ 2) / (s - 2 * l * v ^ 2)) := by
    rw [div_self h, mul_one]
  calc -(2 * l) - (2 * l * v) ^ 2 / (s - 2 * l * v ^ 2)
      = -(2 * l) * ((s - 2 * l * v ^ 2) / (s - 2 * l * v ^ 2)) - (2 * l * v) ^ 2 / (s - 2 * l * v ^ 2) := by
        rw [← e]
    _ = -(2 * l) * (s / (s - 2 * l * v ^ 2)) := by ring

theorem tilted_mass (l v u ep : ℝ) (hu : u ≠ 0) (h : l * (u ^ 2 - v ^ 2) * u = ep) :
    l * (u ^ 2 - v ^ 2) = ep / u := by
  rw [eq_div_iff hu]; exact h

theorem type_B (a b c k : ℝ) (ha : a ≠ 0) (hb : 0 ≤ a * b) :
    let w := (c - Real.sqrt (c ^ 2 + 4 * a * b * k ^ 2)) / (2 * a)
    a * w ^ 2 - c * w - b * k ^ 2 = 0 := by
  intro w
  have hs : 0 ≤ c ^ 2 + 4 * a * b * k ^ 2 := by nlinarith [sq_nonneg c, mul_nonneg hb (sq_nonneg k)]
  have q := Real.sq_sqrt hs
  have hw : 2 * a * w = c - Real.sqrt (c ^ 2 + 4 * a * b * k ^ 2) := by
    show 2 * a * ((c - Real.sqrt (c ^ 2 + 4 * a * b * k ^ 2)) / (2 * a)) = _
    rw [mul_div_assoc', mul_comm (2 * a), mul_div_assoc, div_self (mul_ne_zero two_ne_zero ha), mul_one]
  have r : (2 * a * w - c) ^ 2 = c ^ 2 + 4 * a * b * k ^ 2 := by
    rw [hw]; linear_combination q
  have z : 4 * a * (a * w ^ 2 - c * w - b * k ^ 2) = 0 := by linear_combination r
  rcases mul_eq_zero.mp z with h | h
  · exact absurd h (mul_ne_zero four_ne_zero ha)
  · exact h

theorem type_A (a b k cs : ℝ) (h : a * cs ^ 2 = b) : a * (cs * k) ^ 2 - b * k ^ 2 = 0 := by
  rw [← h]; ring

theorem electroweak_count : 4 * 2 + 4 = 3 * 3 + 2 + 1 := by decide

theorem watanabe_murayama_examples : 0 + 2 * 1 = 3 - 1 ∧ 2 + 2 * 0 = 3 - 1 := by decide

end

end WikiPhysics.GoldstoneBoson
