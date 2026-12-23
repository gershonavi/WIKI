import WikiPhysics.Basic

/-!
# Anode (canal, positive) rays — the parabola method and neon isotopes

* Experimental axiom: standard atomic weight of neon (IUPAC), A_r(Ne) = 20.1797 ± 0.0006.
* Test: positive-ray analysis (Thomson and Aston, 1913) showed neon to be a mixture of isotopes.
  With the isotopic abundances 0.9048, 0.0027, 0.0925 (IUPAC) and the isotope masses
  19.9924402, 20.9938467, 21.9913851 u (atomic mass evaluation), the weighted mean is
  20.18005, inside the bar (`within_error_bar`). A single species of mass 20 (the whole-number
  hypothesis) is excluded. The abundances themselves are measured with mass spectrometers, so
  this is a consistency check of the isotope picture rather than an independent prediction.
* Theory (algebra): for deflections x = qELD/(mv²) and y = qBLD/(mv), y²/x = (q/m)·B²LD/E, the
  same parabola for all speeds; ion speed after acceleration v² = 2qV/m.
-/

namespace WikiPhysics.AnodeRay

def neonWeight : Bar := ⟨20.1797 - 0.0006, 20.1797 + 0.0006⟩

axiom arNe : ℝ
axiom arNe_measured : neonWeight.mem arNe

noncomputable def meanMass : ℝ := 0.9048 * 19.9924402 + 0.0027 * 20.9938467 + 0.0925 * 21.9913851

theorem abundances_sum : (0.9048 : ℝ) + 0.0027 + 0.0925 = 1 := by norm_num

theorem within_error_bar : neonWeight.mem meanMass := by
  unfold meanMass; constructor <;> norm_num [neonWeight]

theorem whole_number_excluded : ¬ neonWeight.mem 20 := by
  rintro ⟨h, _⟩
  have h' : (20.1797 - 0.0006 : ℝ) ≤ 20 := h
  norm_num at h'

/-- The parabola: y²/x is independent of the speed v. -/
theorem parabola (q m E B L D v : ℝ) (hq : q ≠ 0) (hm : m ≠ 0) (hE : E ≠ 0) (hL : L ≠ 0)
    (hD : D ≠ 0) (hv : v ≠ 0) :
    (q * B * L * D / (m * v))^2 / (q * E * L * D / (m * v^2)) = (q / m) * (B^2 * L * D / E) := by
  field_simp; ring

/-- A proton accelerated through 5 kV: v² = 2eV/m_p ∈ [9.57, 9.59] × 10¹¹ m²/s² (v ≈ 9.8 × 10⁵ m/s). -/
theorem proton_speed_sq :
    (9.57e11 : ℝ) ≤ 2 * 1.602176634e-19 * 5000 / 1.67262192e-27 ∧
    2 * 1.602176634e-19 * 5000 / 1.67262192e-27 ≤ (9.59e11 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.AnodeRay
