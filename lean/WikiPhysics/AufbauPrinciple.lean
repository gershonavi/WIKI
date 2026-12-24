import WikiPhysics.Basic

/-!
# Aufbau principle — why 4s fills before 3d in potassium

In hydrogen the energy depends only on n, so 3d (n = 3) lies below 4s (n = 4). In potassium
the measured levels show the opposite, as the Madelung (n + ℓ) rule says: the 4s electron
penetrates the argon core and is bound far more strongly than a hydrogenic n = 4 electron.

* Constant taken as given: Rydberg energy 13.6057 eV.
* Experimental axioms (atomic spectra of potassium, binding energies below the K⁺ limit):
  4s: 4.3407 eV, with *our* bar ± 0.0010; 3d: 1.6707 eV (= 4.3407 − 2.6700), with *our*
  bar ± 0.0010.
* `fourS_below_threeD`: every pair of values in the bars has the 4s electron more strongly
  bound than the 3d electron, i.e. 4s is lower, as the Madelung rule predicts;
* `hydrogenic_excluded`: the hydrogenic n = 4 binding energy, 13.6057/16 eV, is far outside
  the 4s bar;
* `quantum_defect_s` (propagation only): every 4s binding energy in the bar gives an effective
  principal quantum number n* = √(Ry/B) between 1.76 and 1.78, i.e. a quantum defect
  δ = 4 − n* between 2.22 and 2.24 (stated as (4 − δ)² = Ry/B).
-/

namespace WikiPhysics.AufbauPrinciple

def Ry : ℝ := 13.6057

def bar4s : Bar := ⟨4.3397, 4.3417⟩
def bar3d : Bar := ⟨1.6697, 1.6717⟩
axiom B4s : ℝ
axiom B3d : ℝ
axiom B4s_measured : bar4s.mem B4s
axiom B3d_measured : bar3d.mem B3d

theorem fourS_below_threeD (a b : ℝ) (ha : bar4s.mem a) (hb : bar3d.mem b) : b < a := by
  obtain ⟨ha1, -⟩ := ha
  obtain ⟨-, hb2⟩ := hb
  norm_num [bar4s, bar3d] at ha1 hb2
  linarith

theorem hydrogenic_excluded : ¬ bar4s.mem (Ry / 16) := by
  unfold bar4s Ry
  rintro ⟨h, -⟩; norm_num at h

theorem quantum_defect_s (B : ℝ) (hB : bar4s.mem B) :
    (4 - 2.24 : ℝ) ^ 2 < Ry / B ∧ Ry / B < (4 - 2.22 : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := hB
  norm_num [bar4s] at h1 h2
  have hpos : 0 < B := by linarith
  unfold Ry
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end WikiPhysics.AufbauPrinciple
