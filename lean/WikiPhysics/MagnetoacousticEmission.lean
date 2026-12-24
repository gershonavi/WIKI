import WikiPhysics.Basic

/-!
# Magnetoacoustic emission — which domain walls change the strain

* Axioms (room-temperature magnetostriction constants of iron; handbook values, the bars are
  ours): λ₁₀₀ = (20.7 ± 0.5) × 10⁻⁶ and λ₁₁₁ = (−21.2 ± 0.5) × 10⁻⁶.
* Theory: for a cubic crystal magnetised along a ⟨100⟩ axis, the strain along an axis at angle θ
  to the magnetisation is λ(θ) = (3/2) λ₁₀₀ (cos²θ − 1/3). Algebra: a 180° wall (θ → θ + π,
  cos → −cos) leaves λ unchanged — it is silent; a 90° wall changes it by (3/2) λ₁₀₀.
* Propagated: the 90° jump (3/2) λ₁₀₀ ∈ [30.3, 31.8] × 10⁻⁶; the isotropic (Akulov) average
  λ_s = (2λ₁₀₀ + 3λ₁₁₁)/5 ∈ [−5.0, −3.9] × 10⁻⁶. Propagation only.
-/

namespace WikiPhysics.MagnetoacousticEmission

def lam100 : Bar := ⟨20.7e-6 - 0.5e-6, 20.7e-6 + 0.5e-6⟩
def lam111 : Bar := ⟨-21.2e-6 - 0.5e-6, -21.2e-6 + 0.5e-6⟩

axiom l100 : ℝ
axiom l100_measured : lam100.mem l100
axiom l111 : ℝ
axiom l111_measured : lam111.mem l111

noncomputable def strain (l c : ℝ) : ℝ := 3 / 2 * l * (c ^ 2 - 1 / 3)

theorem wall180_silent (l c : ℝ) : strain l (-c) = strain l c := by
  unfold strain; ring

theorem wall90_jump (l : ℝ) : strain l 1 - strain l 0 = 3 / 2 * l := by
  unfold strain; ring

theorem jump_within (l : ℝ) (h : lam100.mem l) :
    (30.3e-6 : ℝ) ≤ 3 / 2 * l ∧ 3 / 2 * l ≤ (31.8e-6 : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (20.7e-6 - 0.5e-6 : ℝ) ≤ l := h1
  have h2' : l ≤ (20.7e-6 + 0.5e-6 : ℝ) := h2
  constructor <;> linarith

theorem akulov_within (a b : ℝ) (ha : lam100.mem a) (hb : lam111.mem b) :
    (-5.0e-6 : ℝ) ≤ (2 * a + 3 * b) / 5 ∧ (2 * a + 3 * b) / 5 ≤ (-3.9e-6 : ℝ) := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have a1' : (20.7e-6 - 0.5e-6 : ℝ) ≤ a := a1
  have a2' : a ≤ (20.7e-6 + 0.5e-6 : ℝ) := a2
  have b1' : (-21.2e-6 - 0.5e-6 : ℝ) ≤ b := b1
  have b2' : b ≤ (-21.2e-6 + 0.5e-6 : ℝ) := b2
  constructor <;> linarith

/-- Elastic energy released by a 90° jump in a (10 μm)³ region of iron (E = 211 GPa):
½ E ε² V with ε = 31 × 10⁻⁶ is about 10⁻¹³ J. -/
theorem jump_energy : (1 / 2 : ℝ) * 211e9 * (31e-6) ^ 2 * (10e-6) ^ 3 = 1.013855e-13 := by norm_num

end WikiPhysics.MagnetoacousticEmission
