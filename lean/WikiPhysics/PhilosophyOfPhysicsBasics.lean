import Mathlib

/-!
# Philosophy of physics — פילוסופיה של הפיזיקה

* `chsh_pointwise`: if A, A', B, B' are ±1 then A(B+B') + A'(B−B') is 2 or −2. `chsh_average`: a finite weighted average of such numbers lies in [−2, 2].
* `quantum_value`: 4·cos 45° = 2√2 > 2.82.
* `delft_excludes_local`: with the PUBLISHED value S = 2.42 ± 0.20 (axiom, Hensen et al. 2015) the bound 2 is outside the error bar.
  This is a ONE standard deviation bar: the paper itself quotes a P-value of 0.039.
* `norton_velocity`, `norton_acceleration`, `norton_root`: r = (t−T)⁴/144 satisfies r'' = √r (derivatives proved).
* `andromeda`: 4.2–4.3 days. `gas_ten`, `gas_hundred`: probabilities 2^(−N).
-/

namespace WikiPhysics.PhilosophyOfPhysicsBasics

noncomputable section

theorem chsh_pointwise (A A' B B' : ℝ) (hA : A = 1 ∨ A = -1) (hA' : A' = 1 ∨ A' = -1) (hB : B = 1 ∨ B = -1) (hB' : B' = 1 ∨ B' = -1) :
    A * (B + B') + A' * (B - B') = 2 ∨ A * (B + B') + A' * (B - B') = -2 := by
  rcases hA with h1 | h1 <;> rcases hA' with h2 | h2 <;> rcases hB with h3 | h3 <;> rcases hB' with h4 | h4 <;>
    rw [h1, h2, h3, h4] <;> norm_num

theorem chsh_average {ι : Type*} (I : Finset ι) (w s : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (h1 : ∑ i ∈ I, w i = 1) (hs : ∀ i ∈ I, |s i| ≤ 2) :
    |∑ i ∈ I, w i * s i| ≤ 2 := by
  calc |∑ i ∈ I, w i * s i| ≤ ∑ i ∈ I, |w i * s i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, w i * 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (hs i hi) (hw i hi)
    _ = 2 := by rw [← Finset.sum_mul, h1, one_mul]

theorem quantum_value : 2.82 < 4 * (Real.sqrt 2 / 2) := by
  have h : (1.41 : ℝ) < Real.sqrt 2 := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  linarith

axiom delftS : ℝ
axiom delftS_bar : |delftS - 2.42| ≤ 0.20

theorem delft_excludes_local : 2 < delftS := by
  have h := abs_le.mp delftS_bar
  linarith [h.1]

theorem norton_velocity (T t : ℝ) : HasDerivAt (fun x : ℝ => (x - T) ^ 4 / 144) ((t - T) ^ 3 / 36) t := by
  have h := (((hasDerivAt_id' t).sub_const T).pow 4).div_const 144
  refine h.congr_deriv ?_
  push_cast
  ring

theorem norton_acceleration (T t : ℝ) : HasDerivAt (fun x : ℝ => (x - T) ^ 3 / 36) ((t - T) ^ 2 / 12) t := by
  have h := (((hasDerivAt_id' t).sub_const T).pow 3).div_const 36
  refine h.congr_deriv ?_
  push_cast
  ring

theorem norton_root (T t : ℝ) : Real.sqrt ((t - T) ^ 4 / 144) = (t - T) ^ 2 / 12 := by
  have h : (t - T) ^ 4 / 144 = ((t - T) ^ 2 / 12) ^ 2 := by ring
  rw [h]
  exact Real.sqrt_sq (by positivity)

theorem andromeda : (4.2 : ℝ) < 2.5e6 * (1.4 / 299792458) * 365.25 ∧ (2.5e6 : ℝ) * (1.4 / 299792458) * 365.25 < 4.3 := by
  constructor <;> norm_num

theorem gas_ten : (1 / 2 : ℝ) ^ 10 = 1 / 1024 := by norm_num
theorem gas_hundred : (7.8e-31 : ℝ) < (1 / 2) ^ 100 ∧ (1 / 2 : ℝ) ^ 100 < 7.9e-31 := by constructor <;> norm_num

end

end WikiPhysics.PhilosophyOfPhysicsBasics
