import WikiPhysics.Basic

/-!
# List of physical constants — the weak mixing angle

* Experimental axiom: the on-shell weak mixing angle, sin²θ_W = 1 − (m_W/m_Z)²,
  CODATA 2022 value 0.22305 ± 0.00023.

  **Honesty note.** CODATA does not measure this constant directly: its value is derived from the
  measured W and Z masses (and a global fit). Agreement with 1 − (m_W/m_Z)² computed from the
  measured masses is therefore a consistency check, not an independent test.
* Within: 1 − (80.379/91.1876)² = 0.22301 (PDG 2018: m_W = 80.379 GeV, m_Z = 91.1876 GeV),
  and 1 − (80.3692/91.1880)² = 0.22321 (PDG 2024: m_W = 80.3692 GeV, m_Z = 91.1880 GeV).
* Excluded: the W mass reported by CDF II in 2022 (80.4335 GeV) gives 0.22196, outside the bar;
  the value 1/4 of early estimates; and the MS-bar value at the Z pole, 0.23122, which belongs to a
  different renormalization scheme and must not be compared with the on-shell value.
-/

namespace WikiPhysics.ListOfPhysicalConstants

axiom sin2W : ℝ
axiom codata2022 : (pm 0.22305 0.00023).mem sin2W

def onShell (mW mZ : ℚ) : ℚ := 1 - (mW / mZ) ^ 2

theorem pdg2018_within_error_bar : (pm 0.22305 0.00023).mem ((onShell 80.379 91.1876 : ℚ) : ℝ) := by
  have h1 : (0.22282 : ℚ) ≤ onShell 80.379 91.1876 := by unfold onShell; norm_num
  have h2 : onShell 80.379 91.1876 ≤ (0.22328 : ℚ) := by unfold onShell; norm_num
  constructor
  · change (0.22305 : ℝ) - 0.00023 ≤ _
    have := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at this ⊢; linarith
  · change _ ≤ (0.22305 : ℝ) + 0.00023
    have := (Rat.cast_le (K := ℝ)).mpr h2; push_cast at this ⊢; linarith

theorem cdf2022_excluded : ¬ (pm 0.22305 0.00023).mem ((onShell 80.4335 91.1876 : ℚ) : ℝ) := by
  have h : onShell 80.4335 91.1876 < (0.22200 : ℚ) := by unfold onShell; norm_num
  rintro ⟨hlo, _⟩
  change (0.22305 : ℝ) - 0.00023 ≤ _ at hlo
  have := (Rat.cast_lt (K := ℝ)).mpr h; push_cast at this hlo; linarith

theorem quarter_excluded : ¬ (pm 0.22305 0.00023).mem (0.25 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem msbar_excluded : ¬ (pm 0.22305 0.00023).mem (0.23122 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- cos θ_W = m_W/m_Z lies between 0.8813 and 0.8816 (its square, 1 − sin²θ_W, between 0.7767 and 0.7773) for any value in the bar. -/
theorem cos_sq_window : (0.7767 : ℝ) < 1 - sin2W ∧ 1 - sin2W < 0.7773 := by
  obtain ⟨h1, h2⟩ := codata2022
  change (0.22305 : ℝ) - 0.00023 ≤ sin2W at h1
  change sin2W ≤ (0.22305 : ℝ) + 0.00023 at h2
  constructor <;> linarith

theorem pdg2024_within_error_bar : (pm 0.22305 0.00023).mem ((onShell 80.3692 91.1880 : ℚ) : ℝ) := by
  have h1 : (0.22282 : ℚ) ≤ onShell 80.3692 91.1880 := by unfold onShell; norm_num
  have h2 : onShell 80.3692 91.1880 ≤ (0.22328 : ℚ) := by unfold onShell; norm_num
  constructor
  · change (0.22305 : ℝ) - 0.00023 ≤ _
    have := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at this ⊢; linarith
  · change _ ≤ (0.22305 : ℝ) + 0.00023
    have := (Rat.cast_le (K := ℝ)).mpr h2; push_cast at this ⊢; linarith

end WikiPhysics.ListOfPhysicalConstants
