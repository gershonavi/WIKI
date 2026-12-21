import WikiPhysics.Basic

/-!
# Pauly & C. – Compagnia Venezia Murano — murrine, annealing, copper in Murano glass

* Experimental axiom: the standard atomic weight of copper, Ar(Cu) = 63.546 ± 0.003
  (CIAAW/IUPAC); copper gives Murano's aventurine and copper-ruby glasses.
* Within (honest note: a consistency check with the IUPAC isotopic abundances and AME masses,
  not an independent measurement): 0.6915·m(⁶³Cu) + 0.3085·m(⁶⁵Cu).
* Excluded: pure ⁶³Cu (62.930), the round value 64 and Ar(Zn) = 65.38.
* Calculations: volume conservation of a drawn cane (diameter ∝ stretch^(−1/2): 60 mm → 6 mm
  for a 100-fold stretch); Maxwell relaxation time μ/G at the annealing point
  (10¹² Pa·s / 30 GPa ≈ 33 s); capillary blurring time μℓ/γ of a 10 µm detail at
  10⁵ Pa·s (≈ 3.3 s); tesserae per square metre.
-/

namespace WikiPhysics.PaulyMurano

axiom arCu : ℝ
axiom ciaaw_copper : (pm 63.546 0.003).mem arCu

def isotopicMean : ℝ := 0.6915 * 62.92959772 + 0.3085 * 64.92778970

theorem isotopic_mean_within_error_bar : (pm 63.546 0.003).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem pure_cu63_excluded : ¬ (pm 63.546 0.003).mem (62.92959772 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem round_64_excluded : ¬ (pm 63.546 0.003).mem (64 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem zinc_excluded : ¬ (pm 63.546 0.003).mem (65.38 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Volume conservation: a cane of diameter D stretched s times has diameter d with d²·s = D². -/
theorem cane_drawing : (6 : ℝ) ^ 2 * 100 = 60 ^ 2 ∧ (0.3 : ℝ) * 100 = 30 := by
  constructor <;> norm_num

/-- Maxwell time at the annealing point: 10¹² Pa·s / 30 GPa between 33 and 34 s. -/
theorem maxwell_annealing : (33 : ℝ) < 1e12 / 30e9 ∧ (1e12 : ℝ) / 30e9 < 34 := by
  constructor <;> norm_num

/-- Capillary blurring of a 10 µm detail at 10⁵ Pa·s with γ = 0.3 N/m: between 3.3 and 3.4 s. -/
theorem capillary_blur : (3.3 : ℝ) < 1e5 * 1e-5 / 0.3 ∧ (1e5 : ℝ) * 1e-5 / 0.3 < 3.4 := by
  constructor <;> norm_num

/-- Tesserae of 1 cm × 1 cm: 10 000 per square metre. -/
theorem tesserae_per_m2 : (1 : ℝ) / (0.01 * 0.01) = 10000 := by norm_num

end WikiPhysics.PaulyMurano
