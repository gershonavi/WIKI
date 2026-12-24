import WikiPhysics.BellTest

/-!
# Aspect's experiments (Orsay, 1981–1982)

* Axiom 1 (two-channel polarisers): Aspect, Grangier & Roger, PRL 49, 91 (1982):
  S_exp = 2.697 ± 0.015 at the Bell angles.
* Axiom 2 (time-varying analysers): Aspect, Dalibard & Roger, PRL 49, 1804 (1982):
  S' = 0.101 ± 0.020 for a single-channel inequality of the form S' ≤ 0.
* Within: the quantum prediction that includes the finite polariser efficiencies and the
  solid angle of the lenses, 2.70 (first run) and 0.112 (second run), lies inside both bars.
* Exclusions: the local bound 2 (resp. 0) is excluded; the ideal value 2√2 ≈ 2.828 is also
  excluded — the apparatus is not ideal, which is why the corrected prediction is the one that
  is compared. (The corrected prediction itself is taken from the papers, not derived here.)
* Timing: with analysers 6 m from the source, detection is at 6/c ≈ 20 ns, while a light
  signal between the analysers needs 12/c ≈ 40 ns, longer than the 10 ns switching interval.
-/

namespace WikiPhysics.AspectExperiment
open WikiPhysics

def S2channel : Bar := ⟨2.697 - 0.015, 2.697 + 0.015⟩
def Sswitch : Bar := ⟨0.101 - 0.020, 0.101 + 0.020⟩

axiom S_exp : ℝ
axiom S_exp_measured : S2channel.mem S_exp
axiom S_sw : ℝ
axiom S_sw_measured : Sswitch.mem S_sw

theorem corrected_qm_within : S2channel.mem 2.70 := by
  constructor <;> norm_num [S2channel]

theorem corrected_qm_switch_within : Sswitch.mem 0.112 := by
  constructor <;> norm_num [Sswitch]

theorem local_bound_excluded : ¬ S2channel.mem 2 := by
  rintro ⟨h, _⟩; have h' : (2.697 - 0.015 : ℝ) ≤ 2 := h; norm_num at h'

theorem local_bound_switch_excluded : ¬ Sswitch.mem 0 := by
  rintro ⟨h, _⟩; have h' : (0.101 - 0.020 : ℝ) ≤ 0 := h; norm_num at h'

/-- The ideal quantum value 2√2 is also outside the bar (it is above the upper end 2.712). -/
theorem ideal_excluded : ¬ S2channel.mem (2 * Real.sqrt 2) := by
  rintro ⟨_, h⟩
  have h' : 2 * Real.sqrt 2 ≤ (2.697 + 0.015 : ℝ) := h
  have := WikiPhysics.BellTest.quantum_violates.2
  linarith

/-- Number of standard deviations by which 2 is exceeded: (2.697 − 2)/0.015 > 46. -/
theorem sigma_count : (46 : ℝ) < (2.697 - 2) / 0.015 := by norm_num

/-- Timing with c = 0.299792458 m/ns: 6 m takes < 20.02 ns; 12 m takes > 40 ns > 10 ns. -/
theorem timing : (6 : ℝ) / 0.299792458 < 20.02 ∧ 40 < (12 : ℝ) / 0.299792458 := by
  constructor <;> norm_num

end WikiPhysics.AspectExperiment
