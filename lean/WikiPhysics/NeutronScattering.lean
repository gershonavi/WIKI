import WikiPhysics.Basic

/-!
# Neutron scattering (פיזור נייטרונים)

Checks of the worked examples of the article. The neutron mass is our rounded input
`m_n = 1.67493 × 10⁻²⁷ kg` (CODATA value to six digits).

* **de Broglie wavelength**: a neutron of `25.3 meV` has `λ = h/√(2 m_n E)` between 1.79 and
  1.81 Å (checked through `λ² = h²/(2 m_n E)`); the constant `h²/(2 m_n)` is between 81.7 and
  81.9 meV Å².
* **Born approximation** with the Fermi pseudopotential: `σ = 4π b²`; carbon, `b = 6.646 fm`,
  gives between 5.55 and 5.56 barn; hydrogen, `b = −3.739 fm`, between 1.75 and 1.76 barn.
* **Moderation**: the minimum energy ratio after a head-on collision `((A−1)/(A+1))²` is 0 for
  hydrogen and `121/169` for carbon.
* **Scattering-length density of water**: `H₂O` with `2b_H + b_O = −1.675 fm` and
  `D₂O` with `2b_D + b_O = 19.145 fm`.
* **Spin incoherence** of a spin-½ nucleus: for weights 3/4 and 1/4,
  `⟨b²⟩ − ⟨b⟩² = (3/16)(b₊ − b₋)²` (symbolic identity).

**Experimental axiom**: the incoherent scattering cross-section of bound hydrogen,
`80.26 ± 0.06 b` (Sears 1992 table, as quoted from memory; published bar as we recall it).
The prediction uses the free neutron–proton scattering lengths `a_t = 5.419 fm`,
`a_s = −23.748 fm` (our quoted inputs, from the nucleon–nucleon literature) converted to
bound lengths by `(A + 1)/A = 2.001378` (`A = m_p/m_n`):
`σ_inc = 4π (3/16)(b₊ − b₋)²`, about 80.29 b. We prove it lies inside the bar
(`incoherent_within_error_bar`). The uncertainties of `a_t, a_s` are not propagated.
-/

namespace WikiPhysics.NeutronScattering

open WikiPhysics Real

def mn : ℝ := 1.67493e-27

/-- `λ²` in Å² for `E = 25.3 meV`. -/
noncomputable def lam2 : ℝ := h ^ 2 / (2 * mn * (25.3e-3 * e)) / 1e-20

theorem lam_bounds : 1.79 ^ 2 < lam2 ∧ lam2 < 1.81 ^ 2 := by
  unfold lam2 h mn e; constructor <;> norm_num

/-- `h²/(2 m_n)` in meV Å². -/
noncomputable def EL2 : ℝ := h ^ 2 / (2 * mn) / (1e-3 * e) / 1e-20

theorem EL2_bounds : 81.7 < EL2 ∧ EL2 < 81.9 := by
  unfold EL2 h mn e; constructor <;> norm_num

/-- `σ = 4π b²` in barn (`1 b = 100 fm²`). -/
noncomputable def sigma (b : ℝ) : ℝ := 4 * π * b ^ 2 / 100

theorem sigma_carbon : 5.55 < sigma 6.646 ∧ sigma 6.646 < 5.56 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  unfold sigma; constructor <;> nlinarith

theorem sigma_hydrogen : 1.75 < sigma (-3.739) ∧ sigma (-3.739) < 1.76 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  unfold sigma; constructor <;> nlinarith

theorem moderation : ((1 - 1 : ℝ) / (1 + 1)) ^ 2 = 0 ∧ ((12 - 1 : ℝ) / (12 + 1)) ^ 2 = 121 / 169 := by
  constructor <;> norm_num

theorem water_lengths : 2 * (-3.739 : ℝ) + 5.803 = -1.675 ∧ 2 * (6.671 : ℝ) + 5.803 = 19.145 := by
  constructor <;> norm_num

/-- Spin incoherence identity. -/
theorem spin_incoherence (bp bm : ℝ) :
    (3 / 4 * bp ^ 2 + 1 / 4 * bm ^ 2) - (3 / 4 * bp + 1 / 4 * bm) ^ 2 = 3 / 16 * (bp - bm) ^ 2 := by
  ring

/-- Predicted incoherent cross-section of bound hydrogen (barn). -/
noncomputable def sigmaIncPred : ℝ := 4 * π * (3 / 16) * (2.001378 * (5.419 - (-23.748))) ^ 2 / 100

axiom sigmaIncH : ℝ
/-- `80.26 ± 0.06 b`. -/
axiom sigmaIncH_bar : (pm 80.26 0.06).mem sigmaIncH

theorem incoherent_within_error_bar : (pm 80.26 0.06).mem sigmaIncPred := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  unfold sigmaIncPred pm Bar.mem; constructor <;> nlinarith

/-- Coherent length from the same inputs: `(3b₊ + b₋)/4`, between −3.75 and −3.74 fm. -/
theorem coherent_from_free :
    (-3.75 : ℝ) < 2.001378 * (3 * 5.419 + (-23.748)) / 4 ∧ 2.001378 * (3 * 5.419 + (-23.748)) / 4 < (-3.74 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.NeutronScattering
