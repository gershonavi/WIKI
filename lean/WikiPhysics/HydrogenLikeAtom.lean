import WikiPhysics.Basic

/-!
# Hydrogen-like atom (אטום דמוי מימן)

**Experimental axioms** (cm⁻¹, NIST Handbook of Basic Atomic Spectroscopic Data, He II; the table gives no errors):
* `split`: `2p₃/₂ − 2p₁/₂ = 5.8571`, bar `± 0.02` **ours**;
* `ion`: ionisation limit `438908.8789`, bar `± 0.5` **ours**.
Theorems: `fine_structure_within_error_bar` (`α² Z⁴ R/16`), `no_splitting_excluded`; `bohr_excluded` (`Z² R` with the
reduced mass is outside), and `bohr_relative` (it misses by less than 50 ppm).

Derivations: `ground_state` and `circular_state` (the exponential solves the radial equation), `degeneracy`, `reduced_mass_ratio`
(4.0016), `sodium` (quantum defect), numbers for the 30.4 nm line and uranium.

Not checked: the full set of solutions, the Dirac formula, the Lamb shift; `R` for helium is a decimal input.
* Third experimental axiom: ground-state shift of U⁹¹⁺ from the Dirac point-nucleus value, 460.2 ± 4.6 eV (Gumberidze et al. 2005, published error, quoted in arXiv:1803.06532). `uranium_qed_within_error_bar`: the theory value 463.99 lies inside; `uranium_point_dirac_excluded`: zero shift is excluded.
* `recursion_termination`, `two_s`: the series for u stops at κ = Z/n; the 2s state solves the radial equation. `averages`: ⟨r⟩ = 3/(2Z), ⟨1/r⟩ = Z. `fine_structure_formula`: the gap at n = 2 from the general first-order formula.
* `exotic`: reduced masses of muonium and muonic hydrogen; `sodium_line`: 587 nm from quantum defects (rounded, from memory).
-/

namespace WikiPhysics.HydrogenLikeAtom

open WikiPhysics

noncomputable section

axiom split : ℝ
axiom split_measured : (pm 5.8571 0.02).mem split
axiom ion : ℝ
axiom ion_measured : (pm 438908.8789 0.5).mem ion

/-- Rydberg constant for helium, cm⁻¹ -/
def RHe : ℝ := 109722.2735
def al : ℝ := 7.2973525643e-3

/-- first-order fine structure at `n = 2` -/
def fs (Z : ℝ) : ℝ := al ^ 2 * Z ^ 4 / 16 * RHe

lemma fs_val : (5.842 : ℝ) < fs 2 ∧ fs 2 < (5.844 : ℝ) := by
  unfold fs al RHe; constructor <;> norm_num

theorem fine_structure_within_error_bar : (pm 5.8571 0.02).mem (fs 2) := by
  obtain ⟨a, b⟩ := fs_val
  constructor
  · show (5.8571 : ℝ) - 0.02 ≤ fs 2
    linarith
  · show fs 2 ≤ (5.8571 : ℝ) + 0.02
    linarith

theorem no_splitting_excluded : 0 < split := by
  have h : (5.8571 : ℝ) - 0.02 ≤ split := split_measured.1
  linarith

theorem bohr_excluded : 2 ^ 2 * RHe < ion := by
  have h : (438908.8789 : ℝ) - 0.5 ≤ ion := ion_measured.1
  unfold RHe; linarith

theorem bohr_relative : ion - 2 ^ 2 * RHe < 5e-5 * ion := by
  have h : ion ≤ (438908.8789 : ℝ) + 0.5 := ion_measured.2
  have h2 : (438908.8789 : ℝ) - 0.5 ≤ ion := ion_measured.1
  unfold RHe; linarith

/-- `ψ = e^{−Z r}`: `ψ' = −Z ψ`, `ψ'' = Z² ψ` -/
theorem ground_state (Z r p : ℝ) (hr : r ≠ 0) :
    -(1 / 2) * (Z ^ 2 * p + 2 / r * (-Z * p)) - Z / r * p = -(Z ^ 2 / 2) * p := by
  field_simp
  ring

/-- `R = r^{n−1} e^{−Zr/n}`, `ℓ = n−1`: with `R'/R = (n−1)/r − Z/n` and `R''/R = (R'/R)² − (n−1)/r²` -/
theorem circular_state (Z n r : ℝ) (hr : r ≠ 0) (hn : n ≠ 0) :
    -(1 / 2) * (((n - 1) / r - Z / n) ^ 2 - (n - 1) / r ^ 2 + 2 / r * ((n - 1) / r - Z / n))
      + (n - 1) * n / (2 * r ^ 2) - Z / r = -(Z ^ 2 / (2 * n ^ 2)) := by
  field_simp
  ring

theorem degeneracy (n : ℕ) : ∑ l ∈ Finset.range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- masses in units of the electron mass: proton 1836.1527, helium-4 nucleus 7294.2995 -/
theorem reduced_mass_ratio :
    (4.0016 : ℝ) < 4 * ((7294.2995 / 7295.2995) / (1836.1527 / 1837.1527)) ∧
    4 * ((7294.2995 / 7295.2995) / (1836.1527 / 1837.1527)) < (4.0017 : ℝ) := by
  constructor <;> norm_num

theorem helium_line : (30.3 : ℝ) < 1239.84 / (54.41776 * (1 - 1 / 4)) ∧
    1239.84 / (54.41776 * (1 - 1 / 4)) < (30.4 : ℝ) := by constructor <;> norm_num

theorem sodium : (5.12 : ℝ) < 13.6057 / 1.63 ^ 2 ∧ 13.6057 / 1.63 ^ 2 < (5.13 : ℝ) := by constructor <;> norm_num

/-- ground state of a uranium nucleus: binding energy `mc²(1 − √(1 − (92α)²))` in keV -/
theorem uranium : (132 : ℝ) < 510.999 * (1 - Real.sqrt (1 - (92 * al) ^ 2)) ∧
    510.999 * (1 - Real.sqrt (1 - (92 * al) ^ 2)) < (132.5 : ℝ) := by
  have a : (0.7411 : ℝ) < Real.sqrt (1 - (92 * al) ^ 2) := (Real.lt_sqrt (by norm_num)).2 (by unfold al; norm_num)
  have b : Real.sqrt (1 - (92 * al) ^ 2) < (0.7413 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by unfold al; norm_num)
  constructor <;> linarith

theorem point_nucleus_limit : (137 * al) ^ 2 < 1 ∧ 1 < (138 * al) ^ 2 := by unfold al; constructor <;> norm_num

axiom uShift : ℝ
axiom uShift_measured : (pm 460.2 4.6).mem uShift

theorem uranium_qed_within_error_bar : (pm 460.2 4.6).mem 463.99 := by
  constructor
  · show (460.2 : ℝ) - 4.6 ≤ 463.99
    norm_num
  · show (463.99 : ℝ) ≤ 460.2 + 4.6
    norm_num

theorem uranium_point_dirac_excluded : 0 < uShift := by
  have h : (460.2 : ℝ) - 4.6 ≤ uShift := uShift_measured.1
  linarith

theorem recursion_termination (Z k l : ℝ) (h : k + l + 1 ≠ 0) : 2 * (Z / (k + l + 1) * (k + l + 1) - Z) = 0 := by
  rw [div_mul_cancel₀ _ h]; ring

/-- `ψ = (1 − Zr/2) e^{−Zr/2}`: the factor of the exponential in `−½(ψ'' + 2ψ'/r) − Zψ/r = −Z²ψ/8` -/
theorem two_s (Z r : ℝ) (hr : r ≠ 0) :
    -(1 / 2) * ((Z ^ 2 / 2 + Z ^ 2 / 4 * (1 - Z * r / 2)) + 2 / r * (-Z / 2 - Z / 2 * (1 - Z * r / 2)))
      - Z / r * (1 - Z * r / 2) = -(Z ^ 2 / 8) * (1 - Z * r / 2) := by
  field_simp
  ring

theorem averages (Z : ℝ) (hZ : Z ≠ 0) : (6 / (2 * Z) ^ 4) / (2 / (2 * Z) ^ 3) = 3 / (2 * Z) ∧
    (1 / (2 * Z) ^ 2) / (2 / (2 * Z) ^ 3) = Z := by
  constructor <;> first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num)

theorem fine_structure_formula (Z a R : ℝ) :
    -(Z ^ 2 / 4) * R * (1 + (Z * a) ^ 2 / 2 * (1 / 2 - 3 / 8)) - -(Z ^ 2 / 4) * R * (1 + (Z * a) ^ 2 / 2 * (1 / 1 - 3 / 8))
      = a ^ 2 * Z ^ 4 / 16 * R := by ring

theorem exotic : |(206.768 / 207.768 : ℝ) - 0.9952| < 0.0001 ∧ |(206.768 * 1836.153 / (206.768 + 1836.153) : ℝ) - 185.8| < 0.1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem sodium_line : |(1239.84 / (5.14 - 13.6057 / 2.12 ^ 2) : ℝ) - 587| < 1 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.HydrogenLikeAtom
