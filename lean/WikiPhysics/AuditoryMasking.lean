import WikiPhysics.Basic

/-!
# Auditory masking — the width of the auditory filter at 1 kHz

Notched-noise masking experiments measure the equivalent rectangular bandwidth (ERB) of the
auditory filter. Glasberg and Moore summarised them by ERB(f) = 24.7 (4.37 f/kHz + 1) Hz.

* Experimental axiom: the ERB at 1 kHz for young normal-hearing listeners, about 130 Hz,
  with *our* bar 115–150 Hz (individual values scatter by roughly this much).
* `glasberg_moore_within`: the formula gives 132.6 Hz, inside the bar. The formula is a fit
  to data of this kind, so this agreement is partly built in — a weak check.
* `zwicker_excluded`: Zwicker's classical critical bandwidth at 1 kHz, 162 Hz (computed
  outside Lean from 25 + 75 (1 + 1.4 f²)^0.69), lies outside the bar.
* `fletcher_excluded`: Fletcher's 1940 estimate from the critical ratio, about 63 Hz at
  1 kHz (taken as given), lies outside the bar — critical-ratio bands are about 2.5 times
  too narrow.
-/

namespace WikiPhysics.AuditoryMasking

/-- Equivalent rectangular bandwidth in Hz, frequency in Hz. -/
noncomputable def erb (f : ℝ) : ℝ := 24.7 * (4.37 * f / 1000 + 1)

def erbBar : Bar := ⟨115, 150⟩
axiom erb1k : ℝ
axiom erb1k_measured : erbBar.mem erb1k

theorem glasberg_moore_within : erbBar.mem (erb 1000) := by
  unfold erbBar erb
  constructor <;> norm_num

def zwickerCB1k : ℝ := 162
def fletcherCB1k : ℝ := 63

theorem zwicker_excluded : ¬ erbBar.mem zwickerCB1k := by
  unfold erbBar zwickerCB1k
  rintro ⟨-, h⟩; norm_num at h

theorem fletcher_excluded : ¬ erbBar.mem fletcherCB1k := by
  unfold erbBar fletcherCB1k
  rintro ⟨h, -⟩; norm_num at h

end WikiPhysics.AuditoryMasking
