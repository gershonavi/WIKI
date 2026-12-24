import WikiPhysics.Basic

/-!
# Atom probe — time-of-flight mass-to-charge and the Fe²⁺ / Si⁺ overlap

* Exact SI definitions: e = 1.602176634 × 10⁻¹⁹ C; u = 1.66053906660 × 10⁻²⁷ kg (CODATA 2018,
  taken as exact here).
* Theory: an ion of charge ne accelerated through V and drifting a distance L in time t has
  m/n = 2eV(t/L)².
  `tof_example`: V = 5000 V, L = 1 m, t = 2 μs gives m/n ∈ [3.85, 3.87] Da.
* Experimental axiom (illustrative, *our* bar): a spectrum peak at 27.97 ± 0.05 Da.
  Atomic masses (AME, taken as given): ⁵⁶Fe 55.934936 u, ²⁸Si 27.976927 u.
  - `fe2_within` and `si1_within`: both ⁵⁶Fe²⁺ (27.9675) and ²⁸Si⁺ (27.9769) lie in the bar —
    the peak cannot identify the species by mass alone (the overlap problem in the article);
  - `fe1_excluded`, `fe3_excluded`: Fe⁺ (55.93) and Fe³⁺ (18.64) are outside.
  - `resolution_needed`: separating the two needs m/Δm ≥ 2900.
-/

namespace WikiPhysics.AtomProbe

def eC : ℝ := 1.602176634e-19
def uKg : ℝ := 1.66053906660e-27

noncomputable def massToCharge (V t L : ℝ) : ℝ := 2 * eC * V * (t / L) ^ 2 / uKg

theorem tof_example : (3.85 : ℝ) ≤ massToCharge 5000 2e-6 1 ∧ massToCharge 5000 2e-6 1 ≤ 3.87 := by
  unfold massToCharge eC uKg
  constructor
  · rw [le_div_iff₀ (by norm_num)]; norm_num
  · rw [div_le_iff₀ (by norm_num)]; norm_num

def peak : Bar := ⟨27.97 - 0.05, 27.97 + 0.05⟩
axiom mq : ℝ
axiom mq_measured : peak.mem mq

def fe56 : ℝ := 55.934936
def si28 : ℝ := 27.976927

theorem fe2_within : peak.mem (fe56 / 2) := by
  unfold peak fe56; constructor <;> norm_num

theorem si1_within : peak.mem si28 := by
  unfold peak si28; constructor <;> norm_num

theorem fe1_excluded : ¬ peak.mem fe56 := by
  unfold peak fe56; rintro ⟨-, h⟩; norm_num at h

theorem fe3_excluded : ¬ peak.mem (fe56 / 3) := by
  unfold peak fe56; rintro ⟨h, -⟩; norm_num at h

theorem resolution_needed : (2900 : ℝ) ≤ si28 / (si28 - fe56 / 2) := by
  unfold si28 fe56
  rw [le_div_iff₀ (by norm_num)]; norm_num

end WikiPhysics.AtomProbe
