import WikiPhysics.Basic

/-!
# Phosphate glass — Qⁿ connectivity, Nd laser glass, P₄O₁₀

* Experimental axiom: the standard atomic weight of neodymium, Ar(Nd) = 144.242 ± 0.003
  (CIAAW/IUPAC); Nd-doped phosphate glass is the classic high-energy laser glass.
* Within (honest note: a consistency check with the IUPAC isotopic abundances and AME masses,
  not an independent measurement): the abundance-weighted mean of the seven isotopes.
* Excluded: pure ¹⁴²Nd (141.908), the round value 144 and Ar(Pr) = 140.90766.
* Calculations: Qⁿ fractions in x R₂O·(1 − x) P₂O₅ — f(Q²) = x/(1 − x), f(Q³) = (1 − 2x)/(1 − x)
  sum to one; mean number of bridging oxygens (3 − 4x)/(1 − x) is 3, 2, 1 at x = 0, ½, ⅔;
  molar mass of P₄O₁₀; the 1053 nm photon energy and the quantum defect 1 − 808/1053.
-/

namespace WikiPhysics.PhosphateGlass

axiom arNd : ℝ
axiom ciaaw_neodymium : (pm 144.242 0.003).mem arNd

def isotopicMean : ℝ :=
  0.27152 * 141.9077290 + 0.12174 * 142.9098200 + 0.23798 * 143.9100930 + 0.08293 * 144.9125793 +
    0.17189 * 145.9131226 + 0.05756 * 147.9168993 + 0.05638 * 149.9209022

theorem isotopic_mean_within_error_bar : (pm 144.242 0.003).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one :
    (0.27152 : ℝ) + 0.12174 + 0.23798 + 0.08293 + 0.17189 + 0.05756 + 0.05638 = 1 := by norm_num

theorem pure_nd142_excluded : ¬ (pm 144.242 0.003).mem (141.9077290 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem round_144_excluded : ¬ (pm 144.242 0.003).mem (144 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem praseodymium_excluded : ¬ (pm 144.242 0.003).mem (140.90766 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Qⁿ fractions below the metaphosphate composition add up to one. -/
theorem qn_sum (x : ℝ) (hx : x < 1) : x / (1 - x) + (1 - 2 * x) / (1 - x) = 1 := by
  have h : (1 : ℝ) - x ≠ 0 := by linarith
  rw [div_add_div_same, div_eq_one_iff_eq h]; ring

/-- Mean number of bridging oxygens per P: (3 − 4x)/(1 − x) at x = 0, ½, ⅔. -/
theorem bridging_oxygens :
    ((3 : ℝ) - 4 * 0) / (1 - 0) = 3 ∧ ((3 : ℝ) - 4 * (1 / 2)) / (1 - 1 / 2) = 2 ∧
      ((3 : ℝ) - 4 * (2 / 3)) / (1 - 2 / 3) = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Molar mass of P₄O₁₀ with Ar(P) = 30.973761998 and Ar(O) = 15.999. -/
theorem p4o10_molar_mass : (4 : ℝ) * 30.973761998 + 10 * 15.999 = 283.885047992 := by norm_num

/-- Photon energy at 1053 nm (1.177 eV) and quantum defect for an 808 nm pump (≈ 23.3 %). -/
theorem nd_laser :
    (1.177 : ℝ) < h * c / (1053e-9 * e) ∧ h * c / (1053e-9 * e) < (1.178 : ℝ) ∧
      (0.232 : ℝ) < 1 - 808 / 1053 ∧ (1 : ℝ) - 808 / 1053 < 0.233 := by
  unfold h c e; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.PhosphateGlass
