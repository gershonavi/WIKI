import WikiPhysics.Basic

/-!
# X-ray diffraction (עקיפת קרני רנטגן)

Checks of the derivations and worked examples of the article.

* **Laue ⇔ Bragg**: `2(2π/λ) sin θ = 2πn/d ⇔ nλ = 2d sin θ`.
* **Bragg numbers** (`λ = 1.5406 Å`): `sin θ = λ/(2d)` for NaCl (200), Si (111) (with
  `d = a/√3`), Cu (111) and (200); the limiting sphere `d ≥ λ/2 = 0.7703 Å`; the Cu ratio
  `sin²θ₂₀₀/sin²θ₁₁₁ = 4/3` exactly.
* **Structure factors**: BCC `1 + (-1)^{h+k+l}`, FCC `1 + (-1)^{h+k} + (-1)^{h+l} + (-1)^{k+l}`
  at (100), (110), (111), (200), (210), (211); diamond basis factor `1 + iⁿ` vanishes for
  `n = 2, 6`, equals 2 for `n = 4`, and has `|1 + i³|² = 2`.
* **Indexing sequences**: `h²+k²+l²` for the first FCC and diamond reflections.
* **Scherrer** example: `0.9·1.5406/(8.727·10⁻³·0.9397) ∈ (168, 170) Å` (`cos 20°` entered as
  the rounded input 0.9397).
* **Thomson cross section** `8π r_e²/3` with `r_e = 2.8179403 fm` (input) in `(6.65, 6.66)·10⁻²⁹ m²`;
  `(m_e/m_p)²` with rounded masses in `(2.9, 3.0)·10⁻⁷`.
* **`hc/e`** in `keV·Å` lies in `(12.398, 12.399)` (exact SI constants).

**Experimental axioms** (both values quoted from memory, both bars *ours*):
the Cu Kα₁ wavelength `1.540593 ± 0.000002 Å` and the Cu Kα₁ photon energy
`8047.8 ± 0.1 eV`. `energy_within_error_bar` proves that `E = hc/λ`, computed from every
wavelength in the wavelength bar, falls inside the energy bar.
-/

namespace WikiPhysics.XRayDiffraction

open WikiPhysics

noncomputable section

/-! ## Laue and Bragg -/

theorem laue_bragg (lam d θ n : ℝ) (hl : lam ≠ 0) (hd : d ≠ 0) :
    2 * (2 * Real.pi / lam) * Real.sin θ = 2 * Real.pi * n / d ↔ n * lam = 2 * d * Real.sin θ := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    have key : (2 * Real.pi) * (n * lam - 2 * d * Real.sin θ) = 0 := by
      field_simp at h
      linarith
    rcases mul_eq_zero.mp key with h1 | h1
    · exact absurd h1 (by positivity)
    · linarith
  · intro h
    have hn : n = 2 * d * Real.sin θ / lam := by rw [eq_div_iff hl]; linarith
    rw [hn]
    first | (field_simp; ring) | field_simp | ring

/-! ## Bragg numbers -/

theorem nacl200 : 0.2731 < (1.5406 : ℝ) / (2 * (5.640 / 2)) ∧ (1.5406 : ℝ) / (2 * (5.640 / 2)) < 0.2733 := by
  constructor <;> norm_num

theorem si111 : 0.2456 < (1.5406 : ℝ) / (2 * (5.431 / Real.sqrt 3)) ∧
    (1.5406 : ℝ) / (2 * (5.431 / Real.sqrt 3)) < 0.2458 := by
  have a : 1.73205 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have b : Real.sqrt 3 < 1.73206 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs : 0 < Real.sqrt 3 := by linarith
  have e : (1.5406 : ℝ) / (2 * (5.431 / Real.sqrt 3)) = 1.5406 * Real.sqrt 3 / 10.862 := by
    first | (field_simp; ring) | field_simp | ring
  rw [e]
  constructor <;> linarith

theorem cu_ratio : ((1.5406 : ℝ) / (2 * 3.615)) ^ 2 * (2 ^ 2 + 0 + 0)
    = 4 / 3 * (((1.5406 : ℝ) / (2 * 3.615)) ^ 2 * (1 + 1 + 1)) := by ring

theorem limiting_sphere : (1.5406 : ℝ) / 2 = 0.7703 := by norm_num

/-! ## Structure factors (in units of f) -/

def bcc (h k l : ℕ) : ℤ := 1 + (-1) ^ (h + k + l)
def fcc (h k l : ℕ) : ℤ := 1 + (-1) ^ (h + k) + (-1) ^ (h + l) + (-1) ^ (k + l)

theorem bcc_values : bcc 1 0 0 = 0 ∧ bcc 1 1 1 = 0 ∧ bcc 2 1 0 = 0 ∧
    bcc 1 1 0 = 2 ∧ bcc 2 0 0 = 2 ∧ bcc 2 1 1 = 2 := by
  unfold bcc; norm_num

theorem fcc_values : fcc 1 1 1 = 4 ∧ fcc 2 0 0 = 4 ∧ fcc 1 0 0 = 0 ∧ fcc 1 1 0 = 0 ∧
    fcc 2 1 0 = 0 ∧ fcc 2 2 0 = 4 ∧ fcc 3 1 1 = 4 := by
  unfold fcc; norm_num

theorem diamond_200 : (1 : ℂ) + Complex.I ^ 2 = 0 := by simp
theorem diamond_222 : (1 : ℂ) + Complex.I ^ 6 = 0 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Complex.I_sq]; norm_num
theorem diamond_220 : (1 : ℂ) + Complex.I ^ 4 = 2 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num
theorem diamond_111 : Complex.normSq (1 + Complex.I ^ 3) = 2 := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, Complex.I_sq]
  first | (simp [Complex.normSq_apply]; norm_num) | simp [Complex.normSq_apply]

/-! ## Indexing sequences -/

theorem fcc_sequence : 1 + 1 + 1 = 3 ∧ 2 ^ 2 = 4 ∧ 2 ^ 2 + 2 ^ 2 = 8 ∧ 3 ^ 2 + 1 + 1 = 11 ∧
    2 ^ 2 + 2 ^ 2 + 2 ^ 2 = 12 ∧ 4 ^ 2 = 16 := by decide

/-! ## Scherrer -/

theorem scherrer : 168 < 0.9 * (1.5406 : ℝ) / (8.727e-3 * 0.9397) ∧
    0.9 * (1.5406 : ℝ) / (8.727e-3 * 0.9397) < 170 := by
  constructor <;> norm_num

/-! ## Thomson scattering -/

theorem thomson : 6.65e-29 < 8 * Real.pi / 3 * (2.8179403e-15 : ℝ) ^ 2 ∧
    8 * Real.pi / 3 * (2.8179403e-15 : ℝ) ^ 2 < 6.66e-29 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> norm_num <;> nlinarith [p1, p2]

theorem mass_ratio_sq : 2.9e-7 < ((9.109e-31 : ℝ) / 1.6726e-27) ^ 2 ∧
    ((9.109e-31 : ℝ) / 1.6726e-27) ^ 2 < 3.0e-7 := by
  constructor <;> norm_num

/-! ## Energy and wavelength -/

/-- `hc/e` expressed in keV·Å. -/
def hcKeVA : ℝ := h * c / e * 1e10 / 1000

theorem hcKeVA_bounds : 12.398 < hcKeVA ∧ hcKeVA < 12.399 := by
  unfold hcKeVA h c e; constructor <;> norm_num

/-- Cu Kα₁ wavelength (Å). -/
axiom lamCu : ℝ
/-- `1.540593 ± 0.000002 Å`; bar ours, value from memory. -/
axiom lamCu_bar : 1.540591 ≤ lamCu ∧ lamCu ≤ 1.540595

/-- Cu Kα₁ photon energy (eV). -/
axiom ECu : ℝ
/-- `8047.8 ± 0.1 eV`; bar ours, value from memory. -/
axiom ECu_bar : 8047.7 ≤ ECu ∧ ECu ≤ 8047.9

/-- Photon energy in eV from a wavelength in Å: `hc/(e λ)`. -/
def energyOf (lam : ℝ) : ℝ := h * c / e * 1e10 / lam

theorem energy_within_error_bar : 8047.7 ≤ energyOf lamCu ∧ energyOf lamCu ≤ 8047.9 := by
  obtain ⟨a, b⟩ := lamCu_bar
  have hl : 0 < lamCu := by linarith
  unfold energyOf h c e
  constructor
  · rw [le_div_iff₀ hl]; norm_num; linarith
  · rw [div_le_iff₀ hl]; norm_num; linarith

end

end WikiPhysics.XRayDiffraction
