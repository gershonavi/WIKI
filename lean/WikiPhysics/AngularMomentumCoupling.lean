import WikiPhysics.Basic

/-!
# Angular momentum coupling (צימוד תנע זוויתי)

* `count_step`, `count`: `2J + 1 = (J+1)² − J²` and `(j₁+j₂+1)² − (j₁−j₂)² = (2j₁+1)(2j₂+1)`;
* `weights`: the weights 2/3 and 1/3 of `|3/2, 1/2⟩` follow from the lowering factors √2, 1, √3;
* `LS`: `L·S = ½[J(J+1) − L(L+1) − S(S+1)]`; `sodium_upper`, `sodium_lower`, `centre`; `interval`: Landé's rule;
* `lande_upper`, `lande_lower`: g = 4/3 and 2/3;
* `trace_free_gap`: the squared difference of the eigenvalues of the J = 0 matrix is `(15F + ζ)² + 8ζ²`.

Data: levels of lead, cm⁻¹ (NIST): 7819.26 (J = 1), 10650.33 and 21457.80 (J = 2); axiom `gapPb`, the distance of the two
J = 0 levels, 29466.83. The spectroscopic error is tiny; the bar ± 100 is **ours**, the accuracy asked of a two-parameter model.
`lead_within_error_bar`: F and ζ taken from the sums of levels predict the distance inside the bar.

Not checked: the coupling matrices (from the literature), the J = 2 pair.
-/

namespace WikiPhysics.AngularMomentumCoupling

noncomputable section

open Real

theorem count_step (J : ℝ) : 2 * J + 1 = (J + 1) ^ 2 - J ^ 2 := by ring
theorem count (a b : ℝ) : (a + b + 1) ^ 2 - (a - b) ^ 2 = (2 * a + 1) * (2 * b + 1) := by ring

theorem weights : (√2 / √3) ^ 2 = (2 / 3 : ℝ) ∧ (1 / √3) ^ 2 = (1 / 3 : ℝ) := by
  constructor
  · rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  · rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

def LS (J L S : ℝ) : ℝ := (J * (J + 1) - L * (L + 1) - S * (S + 1)) / 2

theorem sodium_upper : LS (3 / 2) 1 (1 / 2) = 1 / 2 := by unfold LS; norm_num
theorem sodium_lower : LS (1 / 2) 1 (1 / 2) = -1 := by unfold LS; norm_num
theorem centre : 4 * LS (3 / 2) 1 (1 / 2) + 2 * LS (1 / 2) 1 (1 / 2) = 0 := by
  rw [sodium_upper, sodium_lower]; norm_num
theorem interval (J L S : ℝ) : LS J L S - LS (J - 1) L S = J := by unfold LS; ring

theorem two_spins : LS 1 (1 / 2) (1 / 2) = 1 / 4 ∧ LS 0 (1 / 2) (1 / 2) = -(3 / 4) := by
  unfold LS; constructor <;> norm_num

def lande (J L S : ℝ) : ℝ := 1 + (J * (J + 1) + S * (S + 1) - L * (L + 1)) / (2 * (J * (J + 1)))
theorem lande_upper : lande (3 / 2) 1 (1 / 2) = 4 / 3 := by unfold lande; norm_num
theorem lande_lower : lande (1 / 2) 1 (1 / 2) = 2 / 3 := by unfold lande; norm_num

/-- `x, y` roots of the characteristic polynomial of `!![−5F−ζ, −√2ζ; −√2ζ, 10F]` -/
theorem trace_free_gap (F z x y : ℝ) (hs : x + y = 5 * F - z) (hp : x * y = (-5 * F - z) * (10 * F) - 2 * z ^ 2) :
    (x - y) ^ 2 = (15 * F + z) ^ 2 + 8 * z ^ 2 := by
  have e : (x - y) ^ 2 = (x + y) ^ 2 - 4 * (x * y) := by ring
  rw [e, hs, hp]; ring

/-! ## Lead -/

def E1 : ℝ := 7819.26
def S2 : ℝ := 10650.33 + 21457.80
def S0 : ℝ := 0 + 29466.83
/-- from `S2 − S0 = −9F + 3ζ/2` and `S2 − 2E1 = 6F + 3ζ/2` -/
def F : ℝ := ((S2 - 2 * E1) - (S2 - S0)) / 15
def ζ : ℝ := ((S2 - 2 * E1) - 6 * F) * (2 / 3)

theorem parameters : (921 : ℝ) < F ∧ F < 923 ∧ (7291 : ℝ) < ζ ∧ ζ < 7293 := by
  unfold ζ F S0 S2 E1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

axiom gapPb : ℝ
axiom gapPb_bar : (pm 29467 100).mem gapPb

theorem lead_within_error_bar : (pm 29467 100).mem √((15 * F + ζ) ^ 2 + 8 * ζ ^ 2) := by
  have v : (29367 : ℝ) ^ 2 < (15 * F + ζ) ^ 2 + 8 * ζ ^ 2 ∧ (15 * F + ζ) ^ 2 + 8 * ζ ^ 2 < (29567 : ℝ) ^ 2 := by
    unfold ζ F S0 S2 E1
    constructor <;> norm_num
  constructor
  · show (29467 : ℝ) - 100 ≤ _
    have := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 29367)).mpr v.1
    linarith
  · show _ ≤ (29467 : ℝ) + 100
    have := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 29567)).mpr v.2
    linarith

end

end WikiPhysics.AngularMomentumCoupling
