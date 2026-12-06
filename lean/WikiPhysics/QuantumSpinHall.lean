import WikiPhysics.Basic

/-!
# Quantum spin Hall effect (אפקט הול ספיני קוונטי)

* **Landauer conductance.** Two helical edge channels, each e²/h: G = 2e²/h between 7.748·10⁻⁵ and 7.749·10⁻⁵ S,
  i.e. R = h/(2e²) between 12906 and 12907 Ω — independent of the sample width.
* **Two Haldane copies.** σ↑ = +e²/h, σ↓ = −e²/h: charge Hall conductance 0, spin Hall conductance
  (ħ/2e)(σ↑ − σ↓) = e/2π = 2 · (e/4π).
* **BHZ numbers for a 7 nm HgTe well.** A = 3.65 eV·Å gives edge velocity A/ħ between 5.54·10⁵ and 5.55·10⁵ m/s;
  M = −10 meV gives a bulk gap 2|M| = 20 meV, between 232 and 233 K.
* **Experimental axiom.** König et al., Science 318 (2007) 766: a 5.5 nm well is a normal insulator, a 7.3 nm
  well a quantum spin Hall insulator; the critical thickness lies in 6.4 ± 0.9 nm. The BHZ prediction
  d_c = 6.3 nm lies inside; a well that is already inverted at 5.0 nm would contradict the bracket.
-/

namespace WikiPhysics.QuantumSpinHall

theorem two_channel_conductance : (7.748e-5 : ℝ) < 2 * e ^ 2 / h ∧ 2 * e ^ 2 / h < 7.749e-5 := by
  unfold e h; constructor <;> norm_num

theorem two_channel_resistance : (12906 : ℝ) < h / (2 * e ^ 2) ∧ h / (2 * e ^ 2) < 12907 := by
  unfold e h; constructor <;> norm_num

/-- With σ↑ = g and σ↓ = −g: total charge Hall conductance vanishes, spin Hall = (ħ/2e)·2g. -/
theorem haldane_copies (g ħ q : ℝ) (hq : q ≠ 0) :
    g + (-g) = 0 ∧ ħ / (2 * q) * (g - (-g)) = ħ * g / q := by
  constructor
  · ring
  · first | (field_simp; ring) | field_simp

theorem edge_velocity : (5.54e5 : ℝ) < 3.65e-10 / 6.582119569e-16 ∧ (3.65e-10 : ℝ) / 6.582119569e-16 < 5.55e5 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem gap_kelvin : (232 : ℝ) < 0.020 / 8.617333262e-5 ∧ (0.020 : ℝ) / 8.617333262e-5 < 233 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- König et al. 2007: critical HgTe thickness bracket, nm. -/
axiom d_c : ℝ
axiom d_c_bracket : (pm 6.4 0.9).mem d_c

theorem bhz_within_error_bar : (pm 6.4 0.9).mem 6.3 := by
  constructor <;> norm_num

theorem thin_inversion_excluded : ¬ (pm 6.4 0.9).mem 5.0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.QuantumSpinHall
