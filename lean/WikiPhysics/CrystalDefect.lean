import WikiPhysics.Basic

/-!
# Crystallographic defect — פגם גבישי

Checks of the derivations and worked numbers in the article.

* `vacancy_fraction_solution`: the equilibrium condition `E_v = kT ln((N − n)/n)` (obtained by setting
  dG/dn = 0 with Stirling's formula for the configurational entropy) is equivalent to
  `n/(N − n) = exp(−E_v/kT)`. The Stirling step itself is not formalised.
* `schottky_half`: `exp(−E/(2kT))² = exp(−E/kT)`, the reason the Schottky (and Frenkel) pair
  fraction has `2kT` in the exponent.
* `choose_small`: the hand counts of the worked example, C(4,1) = 4, C(10,1) = 10, C(10,2) = 45,
  C(10,3) = 120.
* `kT_1000`: k_B T at 1000 K is 0.08617–0.08618 eV (exact SI constants); `ratio_1000`: 1 eV/kT is
  11.60–11.61. The value exp(−11.60) ≈ 9.1e-6 is **not** evaluated in Lean (exp of a large argument);
  `vacancies_per_cm3`: 9.1e-6 × 8.49e22 is 7.72e17–7.73e17 per cm³.
* `burgers_cu`: the fcc Burgers vector `a/√2` for a = 0.3615 nm (copper, approximate) is
  0.2556–0.2557 nm; `burgers_sq`: `(a/√2)² = a²/2` exactly.
* `read_shockley_1deg`: the dislocation spacing `D = b/θ` of a 1° low-angle tilt boundary with
  b = 0.2556 nm is 14.6–14.7 nm.
* `screw_energy`: the screw-dislocation line energy `G b² ln(R/r₀)/(4π)` with G = 48 GPa (copper,
  approximate), b = 0.2556 nm and `ln(R/r₀) = 9.21` (R/r₀ = 10⁴, the logarithm is an input) is
  2.29–2.31 nJ/m; `screw_energy_per_b_eV`: per length b this is 3.6–3.7 eV.

No experimental axiom: the material constants (lattice parameter, shear modulus, formation energies)
are illustrative inputs quoted from memory, and the article presents them as approximate.
-/

namespace WikiPhysics.CrystalDefect

noncomputable section

open WikiPhysics

theorem vacancy_fraction_solution (E kT N n : ℝ) (hkT : 0 < kT) (hn : 0 < n) (hnN : n < N)
    (hE : E = kT * Real.log ((N - n) / n)) : n / (N - n) = Real.exp (-E / kT) := by
  have hpos : 0 < (N - n) / n := div_pos (by linarith) hn
  have h1 : -E / kT = -Real.log ((N - n) / n) := by
    rw [hE]; first | (field_simp; ring) | field_simp
  rw [h1, Real.exp_neg, Real.exp_log hpos, inv_div]

theorem schottky_half (E kT : ℝ) :
    Real.exp (-E / (2 * kT)) ^ 2 = Real.exp (-E / kT) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  by_cases h : kT = 0
  · simp [h]
  · first | (field_simp; ring) | field_simp

theorem choose_small :
    Nat.choose 4 1 = 4 ∧ Nat.choose 10 1 = 10 ∧ Nat.choose 10 2 = 45 ∧ Nat.choose 10 3 = 120 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- Boltzmann constant in eV/K (exact SI ratio k/e). -/
def kBeV : ℝ := kB / e

theorem kT_1000 : (0.08617 : ℝ) < kBeV * 1000 ∧ kBeV * 1000 < 0.08618 := by
  unfold kBeV kB e; constructor <;> norm_num

theorem ratio_1000 : (11.60 : ℝ) < 1 / (kBeV * 1000) ∧ 1 / (kBeV * 1000) < 11.61 := by
  unfold kBeV kB e; constructor <;> norm_num

theorem vacancies_per_cm3 : (7.72e17 : ℝ) < 9.1e-6 * 8.49e22 ∧ (9.1e-6 : ℝ) * 8.49e22 < 7.73e17 := by
  constructor <;> norm_num

def aCu : ℝ := 0.3615

def bfcc (a : ℝ) : ℝ := a / Real.sqrt 2

theorem burgers_sq (a : ℝ) : bfcc a ^ 2 = a ^ 2 / 2 := by
  unfold bfcc
  rw [div_pow, Real.sq_sqrt (by norm_num)]

theorem burgers_cu : (0.2556 : ℝ) < bfcc aCu ∧ bfcc aCu < 0.2557 := by
  have s1 : (1.41421 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < (1.41422 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs : 0 < Real.sqrt 2 := by linarith
  unfold bfcc aCu
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-- Spacing of edge dislocations in a symmetric tilt boundary of angle θ (radians): D = b/θ. -/
def spacing (b θ : ℝ) : ℝ := b / θ

theorem read_shockley_1deg :
    (14.6 : ℝ) < spacing 0.2556 (Real.pi / 180) ∧ spacing 0.2556 (Real.pi / 180) < 14.7 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < Real.pi / 180 := by positivity
  unfold spacing
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Line energy of a screw dislocation, J/m: G b² L / (4π), L = ln(R/r₀). -/
def screwE (G b L : ℝ) : ℝ := G * b ^ 2 * L / (4 * Real.pi)

theorem screw_energy :
    (2.29e-9 : ℝ) < screwE 48e9 0.2556e-9 9.21 ∧ screwE 48e9 0.2556e-9 9.21 < 2.31e-9 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < 4 * Real.pi := by positivity
  unfold screwE
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem screw_energy_per_b_eV :
    (3.6 : ℝ) < screwE 48e9 0.2556e-9 9.21 * 0.2556e-9 / e ∧
      screwE 48e9 0.2556e-9 9.21 * 0.2556e-9 / e < 3.7 := by
  have h := screw_energy
  unfold e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith [h.1]
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith [h.2]

end

end WikiPhysics.CrystalDefect
