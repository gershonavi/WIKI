import WikiPhysics.Basic

/-!
# Canonical quantization (קוונטיזציה קנונית)

**No experimental axiom.** Canonical quantization is a procedure for building quantum
theories; its tests are the predictions of the theories it produces, not a single number
of the procedure itself. The file checks the algebra used in the article:
* in any ring, `[x, p] = c` with `c` commuting with `p` gives `[x, p²] = 2cp`;
* ladder algebra: `a a† − a† a = 1` implies `[N, a†] = a†` and `[N, a] = −a` for `N = a† a`;
* fermions: the 2×2 matrix `b = [[0,1],[0,0]]` satisfies `b² = 0` (Pauli exclusion) and
  `b b† + b† b = 1` with `b† = bᵀ`;
* the classical Poisson-bracket identity behind Groenewold's theorem:
  `{x³, p³} = 9x²p² = 3 {x²p, xp²}` (partial derivatives written out);
* the harmonic-oscillator ground state saturates the uncertainty bound:
  `(ħ/2mω)(mħω/2) = ħ²/4`;
* spontaneous symmetry breaking in `V = gφ⁴ − 2m²φ²`: at `v² = m²/g`, `V'(v) = 0`,
  `V(v) = −m⁴/g`, `V''(v) = 8m² > 0`;
* the zero-point energy of the CO vibration (`2169.8 cm⁻¹`): between 0.1345 and 0.1346 eV.
-/

namespace WikiPhysics.CanonicalQuantization

open WikiPhysics

theorem comm_x_p2 {R : Type*} [Ring R] (x p c : R) (h : x * p - p * x = c) (hc : p * c = c * p) :
    x * (p * p) - (p * p) * x = 2 * c * p := by
  have e : x * (p * p) - (p * p) * x = (x * p - p * x) * p + p * (x * p - p * x) := by noncomm_ring
  rw [e, h, hc, ← add_mul, ← two_mul]

theorem N_adag {R : Type*} [Ring R] (a ad : R) (h : a * ad - ad * a = 1) :
    (ad * a) * ad - ad * (ad * a) = ad := by
  have e : (ad * a) * ad - ad * (ad * a) = ad * (a * ad - ad * a) := by noncomm_ring
  rw [e, h, mul_one]

theorem N_a {R : Type*} [Ring R] (a ad : R) (h : a * ad - ad * a = 1) :
    (ad * a) * a - a * (ad * a) = -a := by
  have e : (ad * a) * a - a * (ad * a) = -((a * ad - ad * a) * a) := by noncomm_ring
  rw [e, h, one_mul]

/-- Fermionic annihilation operator on the two states {empty, occupied}. -/
def bm : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]

theorem pauli_exclusion : bm * bm = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bm, Matrix.mul_apply, Fin.sum_univ_two]

/-- Creation operator `b† = bᵀ`. -/
def bd : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]

theorem bd_transpose : bm.transpose = bd := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem anticommutator : bm * bd + bd * bm = 1 := by
  first
  | (ext i j; fin_cases i <;> fin_cases j <;> simp [bm, bd, Matrix.mul_apply, Fin.sum_univ_two]; done)
  | (rw [Matrix.one_fin_two]; unfold bm bd; simp [Matrix.mul_fin_two]; done)
  | (ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Poisson brackets with the derivatives written out:
`{x³,p³} = (3x²)(3p²) − 0` and `{x²p, xp²} = (2xp)(2xp) − (x²)(p²)`. -/
theorem groenewold_classical (x p : ℝ) :
    (3 * x ^ 2) * (3 * p ^ 2) - 0 * 0 = 3 * ((2 * x * p) * (2 * x * p) - x ^ 2 * p ^ 2) := by
  ring

theorem ground_state_uncertainty (ħ m ω : ℝ) (hm : m ≠ 0) (hω : ω ≠ 0) :
    (ħ / (2 * m * ω)) * (m * ħ * ω / 2) = ħ ^ 2 / 4 := by
  field_simp
  ring

/-- Spontaneous symmetry breaking in `V = g φ⁴ − 2 m² φ²`. -/
theorem ssb (g m v : ℝ) (hg : 0 < g) (hm : 0 < m) (hv : v ^ 2 = m ^ 2 / g) :
    4 * g * v ^ 3 - 4 * m ^ 2 * v = 0 ∧
    g * v ^ 4 - 2 * m ^ 2 * v ^ 2 = -(m ^ 4 / g) ∧
    12 * g * v ^ 2 - 4 * m ^ 2 = 8 * m ^ 2 := by
  have hgv : g * v ^ 2 = m ^ 2 := by rw [hv]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have : 4 * g * v ^ 3 - 4 * m ^ 2 * v = 4 * v * (g * v ^ 2 - m ^ 2) := by ring
    rw [this, hgv]; ring
  · have h4 : v ^ 4 = (v ^ 2) ^ 2 := by ring
    rw [h4, hv]; field_simp; ring
  · have : 12 * g * v ^ 2 = 12 * (g * v ^ 2) := by ring
    rw [this, hgv]; ring

/-- Zero-point energy of CO, `hc ν̃/2` with `ν̃ = 216980 m⁻¹`, in eV. -/
theorem co_zero_point : (0.1345:ℝ) < h * c * 216980 / e / 2 ∧ h * c * 216980 / e / 2 < 0.1346 := by
  unfold h c e; constructor <;> norm_num

end WikiPhysics.CanonicalQuantization
