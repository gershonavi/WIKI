import WikiPhysics.Basic

/-!
# Bloch–Siegert shift (הזזת בלוך–זיגרט)

Experimental input: Forn-Díaz et al., PRL 105, 237001 (2010), flux qubit
coupled to an LC resonator in the ultrastrong regime.  Fitted parameters
(GHz, all divided by 2π): `ω_r = 8.13 ± 0.01`, `g = 0.82 ± 0.03`,
qubit gap at the symmetry point `Δ = 4.20 ± 0.02`; measured Bloch–Siegert
shift "about 50 MHz".  **The paper gives no numerical uncertainty for the
shift**, so the bar `[35, 65] MHz` is *our* bar (±30 %).

Theory: the quantum Bloch–Siegert shift `ω_BS = g²/(ω_q + ω_r)` with
`ω_q = Δ` at the symmetry point.  `shift_within_error_bar` holds for *every*
parameter value inside the fitted bars (50.5–58.7 MHz); the rotating-wave
(Jaynes–Cummings) prediction, zero shift, is excluded.

Exact algebra for the classical (semiclassical) shift: the dressed-state
resonance root `ω = (ω₀/3)(1 + 2√(1 + 3ε/4))`, `ε = (Ω₀/ω₀)²`, solves
`3ω² − 2ω₀ω − (ω₀² + Ω₀²) = 0`, lies above `ω₀` and below the Bloch–Siegert
value `ω₀(1 + ε/4)`; the AC-Stark shift `√(Δ² + Ω²) − Δ ≤ Ω²/(2Δ)`; and the
NMR example `(25 kHz)²/(4 · 400 MHz) = 0.390625 Hz`.
-/

namespace WikiPhysics.BlochSiegert

open WikiPhysics

def wr_bar : Bar := pm 8.13 0.01
def g_bar : Bar := pm 0.82 0.03
def gap_bar : Bar := pm 4.20 0.02
/-- Our bar on the measured shift (GHz). -/
def shift_bar : Bar := ⟨0.035, 0.065⟩
axiom wr : ℝ
axiom wr_in : wr_bar.mem wr
axiom gc : ℝ
axiom gc_in : g_bar.mem gc
axiom qgap : ℝ
axiom qgap_in : gap_bar.mem qgap

noncomputable def bsShift (g wq wr : ℝ) : ℝ := g ^ 2 / (wq + wr)

theorem shift_bounds (g wq w : ℝ) (hg : g_bar.mem g) (hq : gap_bar.mem wq) (hr : wr_bar.mem w) :
    shift_bar.mem (bsShift g wq w) := by
  obtain ⟨g1, g2⟩ := hg; obtain ⟨q1, q2⟩ := hq; obtain ⟨r1, r2⟩ := hr
  simp only [g_bar, gap_bar, wr_bar, pm] at g1 g2 q1 q2 r1 r2
  have hs : 0 < wq + w := by linarith
  unfold bsShift shift_bar
  constructor
  · show (0.035:ℝ) ≤ g ^ 2 / (wq + w)
    rw [le_div_iff₀ hs]; nlinarith
  · show g ^ 2 / (wq + w) ≤ (0.065:ℝ)
    rw [div_le_iff₀ hs]; nlinarith

theorem shift_within_error_bar : shift_bar.mem (bsShift gc qgap wr) :=
  shift_bounds gc qgap wr gc_in qgap_in wr_in

/-- The rotating-wave approximation predicts no shift; that is excluded. -/
theorem rwa_excluded : (0:ℝ) < shift_bar.lo := by norm_num [shift_bar]

/-! ## Semiclassical Bloch–Siegert shift -/

/-- Dressed-state resonance root. -/
noncomputable def wres (w0 eps : ℝ) : ℝ := w0 / 3 * (1 + 2 * Real.sqrt (1 + 3/4 * eps))

theorem wres_solves (w0 O : ℝ) (hw : 0 < w0) :
    let w := wres w0 ((O / w0) ^ 2)
    3 * w ^ 2 - 2 * w0 * w - (w0 ^ 2 + O ^ 2) = 0 := by
  intro w
  have hpos : 0 ≤ 1 + 3/4 * (O / w0) ^ 2 := by positivity
  have hs := Real.sq_sqrt hpos
  have hw' : w0 ≠ 0 := hw.ne'
  simp only [w, wres]
  set s := Real.sqrt (1 + 3/4 * (O / w0) ^ 2) with hsdef
  have hO : O ^ 2 = w0 ^ 2 * (O / w0) ^ 2 := by field_simp
  rw [hO]
  linear_combination (4 * w0 ^ 2 / 3) * hs

/-- The resonance is shifted upward: `ω_res ≥ ω₀`. -/
theorem wres_ge (w0 eps : ℝ) (hw : 0 < w0) (he : 0 ≤ eps) : w0 ≤ wres w0 eps := by
  have h1 : 1 ≤ Real.sqrt (1 + 3/4 * eps) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  unfold wres; nlinarith

/-- ...and lies below the first-order Bloch–Siegert value `ω₀(1 + ε/4)`. -/
theorem wres_le_bs (w0 eps : ℝ) (hw : 0 < w0) (he : 0 ≤ eps) :
    wres w0 eps ≤ w0 * (1 + eps / 4) := by
  have h1 : Real.sqrt (1 + 3/4 * eps) ≤ 1 + 3/8 * eps := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg eps]
  unfold wres; nlinarith

/-- AC-Stark shift of the dressed transition: `√(Δ² + Ω²) − Δ ≤ Ω²/(2Δ)`. -/
theorem ac_stark_bound (D O : ℝ) (hD : 0 < D) :
    Real.sqrt (D ^ 2 + O ^ 2) - D ≤ O ^ 2 / (2 * D) := by
  have h : Real.sqrt (D ^ 2 + O ^ 2) ≤ D + O ^ 2 / (2 * D) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (D + O ^ 2 / (2 * D)) ^ 2 = D ^ 2 + O ^ 2 + (O ^ 2 / (2 * D)) ^ 2 := by
      field_simp; ring
    rw [this]; nlinarith [sq_nonneg (O ^ 2 / (2 * D))]
  linarith

/-- NMR example: `Ω₀/2π = 25 kHz`, `ω₀/2π = 400 MHz`: shift `0.390625 Hz`. -/
theorem nmr_example : ((25e3:ℝ)) ^ 2 / (4 * 400e6) = 0.390625 := by norm_num

end WikiPhysics.BlochSiegert
