import WikiPhysics.Basic

/-!
# Atwood machine — what the acceleration measurement can tell apart

For masses m₁ > m₂ over a pulley whose moment of inertia contributes an effective mass
I/r², Newton's second law gives a = g (m₁ − m₂) / (m₁ + m₂ + I/r²).

Worked example of the article: m₁ = 0.105 kg, m₂ = 0.100 kg; a uniform-disc pulley of mass
0.020 kg (I/r² = 0.010 kg).

* Axiom: local gravitational acceleration g, with *our* bar 9.79–9.83 m/s² (sea-level values
  at mid latitudes).
* This file is **propagation only**: it carries the bar on g through the two formulas.
  - `ideal_bounds`: for every g in the bar, the ideal (massless-pulley) prediction lies in
    0.2387–0.2398 m/s²;
  - `pulley_bounds`: with the pulley's inertia it lies in 0.2276–0.2287 m/s²;
  - `models_disjoint`: the two ranges do not overlap, so a measurement of a to better than
    about 2% decides between the models even without knowing g better than the bar.
-/

namespace WikiPhysics.AtwoodMachine

def gBar : Bar := ⟨9.79, 9.83⟩
axiom gLocal : ℝ
axiom gLocal_mem : gBar.mem gLocal

/-- Acceleration for masses m₁, m₂ and effective pulley mass mp. -/
noncomputable def acc (g m1 m2 mp : ℝ) : ℝ := g * (m1 - m2) / (m1 + m2 + mp)

def idealBar : Bar := ⟨0.2387, 0.2398⟩
def pulleyBar : Bar := ⟨0.2276, 0.2287⟩

theorem ideal_bounds (g : ℝ) (hg : gBar.mem g) : idealBar.mem (acc g 0.105 0.100 0) := by
  obtain ⟨h1, h2⟩ := hg
  norm_num [gBar] at h1 h2
  unfold idealBar acc
  constructor <;> norm_num <;> linarith

theorem pulley_bounds (g : ℝ) (hg : gBar.mem g) : pulleyBar.mem (acc g 0.105 0.100 0.010) := by
  obtain ⟨h1, h2⟩ := hg
  norm_num [gBar] at h1 h2
  unfold pulleyBar acc
  constructor <;> norm_num <;> linarith

theorem models_disjoint (x : ℝ) : ¬ (idealBar.mem x ∧ pulleyBar.mem x) := by
  unfold idealBar pulleyBar
  rintro ⟨⟨h1, -⟩, ⟨-, h2⟩⟩
  norm_num at h1 h2
  linarith

end WikiPhysics.AtwoodMachine
