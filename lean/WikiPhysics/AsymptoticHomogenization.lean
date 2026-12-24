import WikiPhysics.Basic

/-!
# Asymptotic homogenization — effective conductivity of a laminate

* Axioms (handbook values; the bars are ours): thermal conductivity of aluminium
  k₁ = 237 ± 3 W m⁻¹ K⁻¹ and of a cured epoxy k₂ = 0.20 ± 0.02 W m⁻¹ K⁻¹ at room temperature.
* Theory: for a periodic laminate with equal layer fractions, the homogenized conductivity
  across the layers is the harmonic mean k⊥ = 2k₁k₂/(k₁ + k₂), along the layers the arithmetic
  mean (k₁ + k₂)/2 (the 1-D cell problem solved exactly).
* Propagated: k⊥ ∈ [0.359, 0.440] W m⁻¹ K⁻¹ — propagation of our bars only.
* Weak exclusion (model-internal, not a measurement): the naive arithmetic mean is not the
  across-layer value.
* Algebra: harmonic ≤ arithmetic (Wiener bounds), and the worked 1-D example A = 1, 10 gives
  A* = 20/11.
-/

namespace WikiPhysics.AsymptoticHomogenization

def kAl : Bar := ⟨237 - 3, 237 + 3⟩
def kEpoxy : Bar := ⟨0.20 - 0.02, 0.20 + 0.02⟩

axiom k₁ : ℝ
axiom k₁_measured : kAl.mem k₁
axiom k₂ : ℝ
axiom k₂_measured : kEpoxy.mem k₂

noncomputable def kPerp (a b : ℝ) : ℝ := 2 * a * b / (a + b)

theorem kPerp_within (a b : ℝ) (ha : kAl.mem a) (hb : kEpoxy.mem b) :
    (0.359 : ℝ) ≤ kPerp a b ∧ kPerp a b ≤ (0.440 : ℝ) := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have a1' : (237 - 3 : ℝ) ≤ a := a1
  have a2' : a ≤ (237 + 3 : ℝ) := a2
  have b1' : (0.20 - 0.02 : ℝ) ≤ b := b1
  have b2' : b ≤ (0.20 + 0.02 : ℝ) := b2
  have hpos : (0 : ℝ) < a + b := by linarith
  have p1 : 0 ≤ (a - 234) * (2 * b - 0.36) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ a * (0.44 - 2 * b) := mul_nonneg (by linarith) (by linarith)
  unfold kPerp
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem arithmetic_excluded (a b : ℝ) (ha : kAl.mem a) (hb : kEpoxy.mem b) :
    kPerp a b ≠ (a + b) / 2 := by
  intro h
  have hu := (kPerp_within a b ha hb).2
  obtain ⟨a1, _⟩ := ha
  have a1' : (237 - 3 : ℝ) ≤ a := a1
  obtain ⟨b1, _⟩ := hb
  have b1' : (0.20 - 0.02 : ℝ) ≤ b := b1
  rw [h] at hu
  linarith

theorem harmonic_le_arithmetic (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 * a * b / (a + b) ≤ (a + b) / 2 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith [sq_nonneg (a - b)]

theorem worked_1d : (1 : ℝ) / ((1 / 2) / 1 + (1 / 2) / 10) = 20 / 11 := by norm_num

end WikiPhysics.AsymptoticHomogenization
