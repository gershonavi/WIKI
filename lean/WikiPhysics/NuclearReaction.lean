import WikiPhysics.Basic

/-!
# Nuclear reaction (תגובה גרעינית)

Atomic masses (AME 2020, u): ¹H 1.00782503224, ²H 2.0141017781, ⁴He 4.0026032541,
⁶Li 6.0151228874, ⁷Li 7.0160034366, ¹⁴N 14.0030740044, ¹⁷O 16.9991317566. 1 u·c² = 931.49410242 MeV.

* 1 u·c² from m_u, c and e: between 931.49 and 931.50 MeV.
* ⁶Li(d,α)α: Q ≈ 22.37 MeV (not 22.2 MeV, which comes from rounding the masses).
* ⁷Li(p,α)α (Cockcroft–Walton 1932): Q ≈ 17.35 MeV.
* ¹⁴N(α,p)¹⁷O (Rutherford 1917–19): Q ≈ −1.19 MeV; threshold E_th = −Q(1 + m_α/m_N) ≈ 1.53 MeV.
* Threshold derivation: E_cm = E_lab·m_A/(m_a + m_A) = −Q ⇔ E_lab = −Q(m_a + m_A)/m_A.
* 1/v law: σ(1 eV) = 3840 b·√(0.0253/1) ≈ 611 b for ¹⁰B(n,α).
* Direct test of E = mc² (Rainville et al., Nature 2005): 1 − Δmc²/E = (−1.4 ± 4.4)·10⁻⁷.
  E = mc² is inside; any violation of size 10⁻⁵ is excluded.
-/

namespace WikiPhysics.NuclearReaction

def uc2 : ℝ := 931.49410242

theorem dalton_energy :
    931.49 < 1.66053906660e-27 * c ^ 2 / (1e6 * e) ∧ 1.66053906660e-27 * c ^ 2 / (1e6 * e) < 931.50 := by
  unfold c e; constructor <;> norm_num

theorem li6_d_q :
    22.37 < (6.0151228874 + 2.0141017781 - 2 * 4.0026032541) * uc2 ∧
      (6.0151228874 + 2.0141017781 - 2 * 4.0026032541) * uc2 < 22.38 := by
  unfold uc2; constructor <;> norm_num

theorem rounded_value_off : (0.0238 : ℝ) * 931 < 22.2 ∧ (22.2 : ℝ) < 22.37 := by
  constructor <;> norm_num

theorem li7_p_q :
    17.34 < (7.0160034366 + 1.00782503224 - 2 * 4.0026032541) * uc2 ∧
      (7.0160034366 + 1.00782503224 - 2 * 4.0026032541) * uc2 < 17.35 := by
  unfold uc2; constructor <;> norm_num

def qRutherford : ℝ := (14.0030740044 + 4.0026032541 - 16.9991317566 - 1.00782503224) * uc2

theorem rutherford_q : -1.20 < qRutherford ∧ qRutherford < -1.19 := by
  unfold qRutherford uc2; constructor <;> norm_num

theorem rutherford_threshold :
    1.53 < -qRutherford * (1 + 4.0026032541 / 14.0030740044) ∧ -qRutherford * (1 + 4.0026032541 / 14.0030740044) < 1.54 := by
  unfold qRutherford uc2; constructor <;> norm_num

theorem threshold_formula (E Q ma mA : ℝ) (hA : 0 < mA) (ha : 0 < ma) :
    E * mA / (ma + mA) = -Q ↔ E = -Q * (ma + mA) / mA := by
  have h1 : ma + mA ≠ 0 := by positivity
  have h2 : mA ≠ 0 := hA.ne'
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp

theorem one_over_v : 610 < 3840 * Real.sqrt 0.0253 ∧ 3840 * Real.sqrt 0.0253 < 612 := by
  constructor
  · have : (610 / 3840 : ℝ) < Real.sqrt 0.0253 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · have : Real.sqrt 0.0253 < 612 / 3840 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

/-! ## E = mc² -/

axiom deviation : ℝ
axiom deviation_bar : (pm (-1.4e-7) 4.4e-7).mem deviation

theorem emc2_within_error_bar : (pm (-1.4e-7) 4.4e-7).mem 0 := by
  unfold Bar.mem pm; norm_num

theorem violation_excluded (x : ℝ) (hx : 1e-5 ≤ |x|) : ¬ (pm (-1.4e-7) 4.4e-7).mem x := by
  unfold Bar.mem pm; rintro ⟨h1, h2⟩
  rcases le_abs'.mp hx with h | h <;> norm_num at h1 h2 <;> linarith

end WikiPhysics.NuclearReaction
