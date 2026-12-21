import WikiPhysics.Basic

/-!
# Bioactive glass — composition of Bioglass 45S5 and strength of a 13-93 scaffold

* Experimental axiom: compressive strength of robocast 13-93 bioactive-glass scaffolds,
  86 ± 9 MPa (Liu et al. 2013, quoted mean ± standard deviation).
* Within: the lower end of the usual range quoted for human cortical bone in compression,
  90 MPa — the scaffold is "close to cortical bone" as the article says. (A literature range,
  not a measured bar; the comparison is only indicative.)
* Excluded: the upper end of trabecular bone (12 MPa) and the dense laser-sintered 13-93
  (157 MPa, Kolan et al.).
* Calculations for 45S5 (45 SiO₂, 24.5 Na₂O, 24.5 CaO, 6 P₂O₅ wt%): the Ca/P molar ratio lies
  between 5.1 and 5.2 ("5:1"); SiO₂ is below 60 mol% (46.1 %); and Hill's network
  connectivity, with phosphorus as orthophosphate, lies between 2.10 and 2.13 — chains of SiO₄
  (Q²), as the ²⁹Si NMR shows.
-/

namespace WikiPhysics.BioactiveGlass

axiom sigmaC : ℝ
axiom liu2013 : (pm 86 9).mem sigmaC

theorem cortical_lower_bound_within_error_bar : (pm 86 9).mem (90 : ℝ) := by
  constructor <;> norm_num

theorem trabecular_excluded : ¬ (pm 86 9).mem (12 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem dense_sls_excluded : ¬ (pm 86 9).mem (157 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- Moles per 100 g of 45S5. -/
noncomputable def nSi : ℝ := 45 / 60.084
noncomputable def nNa : ℝ := 24.5 / 61.979
noncomputable def nCa : ℝ := 24.5 / 56.077
noncomputable def nP2O5 : ℝ := 6 / 141.944

theorem ca_p_ratio_window : 5.1 < nCa / (2 * nP2O5) ∧ nCa / (2 * nP2O5) < 5.2 := by
  unfold nCa nP2O5; constructor <;> norm_num

theorem silica_below_60_mol_percent : nSi / (nSi + nNa + nCa + nP2O5) < 0.6 := by
  unfold nSi nNa nCa nP2O5; norm_num

/-- Hill's network connectivity (P as orthophosphate). -/
noncomputable def networkConnectivity : ℝ :=
  (4 * nSi - 2 * (nNa + nCa - 3 * nP2O5)) / nSi

theorem network_connectivity_window : 2.10 < networkConnectivity ∧ networkConnectivity < 2.13 := by
  unfold networkConnectivity nSi nNa nCa nP2O5; constructor <;> norm_num

end WikiPhysics.BioactiveGlass
