import WikiPhysics.Basic

/-!
# Radiothermoluminescence — glow-peak condition and dating arithmetic

* Axioms (illustrative laboratory values; the bars are ours, not published measurements):
  equivalent (paleo)dose of a sample P = 5.0 ± 0.3 Gy and environmental dose rate
  Ḋ = 2.5 ± 0.2 mGy per year.
* Theory: age = P / Ḋ. Propagated: age ∈ [1.74, 2.31] thousand years — propagation only.
* Algebra: for first-order (Randall–Wilkins) kinetics the glow maximum satisfies
  βE/(kT²) = s e^{−E/kT}; the identity d/dT[ln p] = E/(kT²) for p = s e^{−E/kT} is the step used
  (checked here in its algebraic form: E/(kT²) · kT² = E).
-/

namespace WikiPhysics.Radiothermoluminescence

def paleodose : Bar := ⟨5.0 - 0.3, 5.0 + 0.3⟩
def doseRate : Bar := ⟨2.5e-3 - 0.2e-3, 2.5e-3 + 0.2e-3⟩

axiom P : ℝ
axiom P_measured : paleodose.mem P
axiom Ddot : ℝ
axiom Ddot_measured : doseRate.mem Ddot

theorem age_within (p d : ℝ) (hp : paleodose.mem p) (hd : doseRate.mem d) :
    (1740 : ℝ) ≤ p / d ∧ p / d ≤ 2305 := by
  obtain ⟨p1, p2⟩ := hp
  obtain ⟨d1, d2⟩ := hd
  have p1' : (5.0 - 0.3 : ℝ) ≤ p := p1
  have p2' : p ≤ (5.0 + 0.3 : ℝ) := p2
  have d1' : (2.5e-3 - 0.2e-3 : ℝ) ≤ d := d1
  have d2' : d ≤ (2.5e-3 + 0.2e-3 : ℝ) := d2
  have hpos : (0 : ℝ) < d := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem peak_step (E k T : ℝ) (hk : k ≠ 0) (hT : T ≠ 0) : E / (k * T ^ 2) * (k * T ^ 2) = E := by
  rw [div_mul_cancel₀ _ (mul_ne_zero hk (pow_ne_zero 2 hT))]

end WikiPhysics.Radiothermoluminescence
