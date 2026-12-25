import WikiPhysics.Basic

/-!
# Phase integral (אינטגרל הפאזה)

Experimental input (axiom): the hydrogen 1S–2S interval,
`2 466 061 413 187.018 kHz` (Parthey et al. 2011), with **our** bar ±1×10⁻⁵ relative
(the Bohr–Sommerfeld formula ignores fine structure and the Lamb shift).

Theory: Bohr–Sommerfeld for hydrogen, `ν = (3/4) R∞c · m_r/m_e`, with
`R∞c = 3.2898419602508e15 Hz` and `m_p/m_e = 1836.15267343` (inputs; note that
R∞ is itself determined from such measurements, so this is a consistency check).

Checks:
* `ellipse_area`: `π √(2mE) √(2E/(mω²)) = 2πE/ω` (in squared form);
* `oscillator_exact`: `2πE/ω = 2πħ(n + 1/2) ⟹ E = ħω(n + 1/2)`;
* `box_exact`: `2L√(2mE) = 2πħ(n+1) ⟹ E = π²ħ²(n+1)²/(2mL²)` (squared form);
* `hydrogen_1s2s_within`: the Bohr–Sommerfeld value lies inside our bar, and
  `hydrogen_1s2s_outside_1e6`: not inside a ±1e-6 bar (honest: relativistic and
  QED corrections at the 9e-6 level are missing).
-/

namespace WikiPhysics.PhaseIntegral

open WikiPhysics

theorem ellipse_area (m E ω : ℝ) (hm : 0 < m) (hω : 0 < ω) (hE : 0 ≤ E) :
    (Real.sqrt (2 * m * E) * Real.sqrt (2 * E / (m * ω ^ 2))) ^ 2 = (2 * E / ω) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp; ring

theorem oscillator_exact (E ω hb n : ℝ) (hω : ω ≠ 0)
    (h : 2 * Real.pi * E / ω = 2 * Real.pi * hb * (n + 1 / 2)) : E = hb * ω * (n + 1 / 2) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at h
  have : 2 * Real.pi * E = 2 * Real.pi * (hb * ω * (n + 1 / 2)) := by linarith
  have h2 : (2 * Real.pi) ≠ 0 := by positivity
  exact mul_left_cancel₀ h2 this

theorem box_exact (L m E hb n : ℝ) (hL : 0 < L) (hm : 0 < m)
    (h : (2 * L) ^ 2 * (2 * m * E) = (2 * Real.pi * hb * (n + 1)) ^ 2) :
    E = Real.pi ^ 2 * hb ^ 2 * (n + 1) ^ 2 / (2 * m * L ^ 2) := by
  field_simp
  nlinarith [h]

def H1S2S_bar : Bar := ⟨2466061413187.018e3 * (1 - 1e-5), 2466061413187.018e3 * (1 + 1e-5)⟩
def H1S2S_tight : Bar := ⟨2466061413187.018e3 * (1 - 1e-6), 2466061413187.018e3 * (1 + 1e-6)⟩
axiom nu_meas : ℝ
axiom nu_meas_in : H1S2S_bar.mem nu_meas

noncomputable def nu_BS : ℝ := 3 / 4 * 3.2898419602508e15 * (1 / (1 + 1 / 1836.15267343))

theorem hydrogen_1s2s_within : H1S2S_bar.mem nu_BS := by
  constructor <;> norm_num [H1S2S_bar, nu_BS]

theorem hydrogen_1s2s_outside_1e6 : ¬ H1S2S_tight.mem nu_BS := by
  simp only [H1S2S_tight, nu_BS]; norm_num

end WikiPhysics.PhaseIntegral
