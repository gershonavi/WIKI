import WikiPhysics.Basic

/-!
# Single-layer (2D) materials — worked numbers

* graphene geometry: hexagon area (3√3/2)a² per two atoms (a = 0.142 nm), areal mass ≈ 0.76 mg/m²,
  specific surface area ≈ 2630 m²/g;
* universal optical absorption πα ≈ 2.3 %;
* moiré periods: graphene on hBN (1.8 % mismatch) and magic-angle bilayer (1.1°);
* membrane indentation (cubic term E q³ δ³ / a²);
* the 2D Young's modulus of graphene from graphite's in-plane stiffness, vs Lee et al. (2008).
-/

namespace WikiPhysics.SingleLayerMaterials

/-- Area per two carbon atoms: (3√3/2)·(0.142 nm)², with √3 ∈ (1.7320, 1.7321):
∈ (0.05238, 0.05239) nm². -/
theorem cell_area (s : ℝ) (h1 : 1.7320 < s) (h2 : s < 1.7321) :
    (0.05238 : ℝ) < 3 * s / 2 * 0.142 ^ 2 ∧ 3 * s / 2 * (0.142 : ℝ) ^ 2 < 0.05239 := by
  constructor <;> nlinarith

/-- Areal mass: 2 atoms × 12.011 u × 1.66054e-27 kg per 5.2388e-20 m² ∈ (0.761, 0.762) mg/m². -/
theorem areal_mass : (0.761e-6 : ℝ) < 2 * 12.011 * 1.66054e-27 / 5.2388e-20 ∧
    (2 : ℝ) * 12.011 * 1.66054e-27 / 5.2388e-20 < 0.762e-6 := by
  constructor <;> norm_num

/-- Specific surface area (both faces): 2 / (0.7614 mg/m² in g/m²) ∈ (2626, 2627) m²/g. -/
theorem specific_area : (2626 : ℝ) < 2 / 0.7614e-3 ∧ (2 : ℝ) / 0.7614e-3 < 2627 := by
  constructor <;> norm_num

/-- Optical absorption of one layer, πα with 1/α = 137.036: ∈ (2.29 %, 2.30 %). -/
theorem absorption : (0.0229 : ℝ) < Real.pi / 137.036 ∧ Real.pi / 137.036 < (0.0230 : ℝ) := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Moiré of graphene on hBN (δ = 1.8 %): a/δ = 0.246/0.018 ∈ (13.6, 13.7) nm. -/
theorem moire_hbn : (13.6 : ℝ) < 0.246 / 0.018 ∧ (0.246 : ℝ) / 0.018 < 13.7 := by
  constructor <;> norm_num

/-- Magic-angle bilayer: a/(2 sin(θ/2)) with 2 sin(0.55°) ≈ 0.0192 rad: 0.246/0.0192 ∈ (12.8, 12.82) nm. -/
theorem moire_magic : (12.8 : ℝ) < 0.246 / 0.0192 ∧ (0.246 : ℝ) / 0.0192 < 12.82 := by
  constructor <;> norm_num

/-- Indentation, cubic term E q³ δ³/a² for E = 340 N/m, q = 0.9795, δ = 100 nm, a = 0.75 μm:
∈ (567, 569) nN. -/
theorem indentation : (567e-9 : ℝ) < 340 * 0.9795 ^ 3 * (100e-9) ^ 3 / (0.75e-6) ^ 2 ∧
    (340 : ℝ) * 0.9795 ^ 3 * (100e-9) ^ 3 / (0.75e-6) ^ 2 < 569e-9 := by
  constructor <;> norm_num

/-- 2D → 3D: E = E₂D / t with t = 0.335 nm: 340/0.335e-9 ≈ 1.01 TPa; strength 42/0.335e-9 ≈ 125 GPa. -/
theorem to_3d : (1.01e12 : ℝ) < 340 / 0.335e-9 ∧ (340 : ℝ) / 0.335e-9 < 1.02e12 ∧
    (125e9 : ℝ) < 42 / 0.335e-9 ∧ (42 : ℝ) / 0.335e-9 < 126e9 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- In-plane stiffness of graphite, C₁₁ = 1060 GPa, times the layer spacing 0.335 nm:
E₂D ≈ 355 N/m. -/
def E2Dgraphite : ℝ := 1060e9 * 0.335e-9

/-- Lee, Wei, Kysar & Hone (2008): E₂D = 340 ± 50 N/m. -/
axiom E2D : ℝ
axiom E2D_measured : (pm 340 50).mem E2D

theorem graphite_within_error_bar : (pm 340 50).mem E2Dgraphite := by
  unfold E2Dgraphite; constructor <;> norm_num

/-- A sheet one layer thick with copper's modulus (130 GPa × 0.335 nm ≈ 44 N/m) is excluded. -/
theorem copper_like_excluded : ¬ (pm 340 50).mem (130e9 * 0.335e-9) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.SingleLayerMaterials
