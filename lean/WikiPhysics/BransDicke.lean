import WikiPhysics.Basic

/-!
# Brans–Dicke theory (תורת בראנס–דיקה)

Experimental input (axiom): the Cassini Shapiro-delay measurement
(Bertotti, Iess & Tortora 2003, Nature 425, 374): `γ − 1 = (2.1 ± 2.3) × 10⁻⁵`.

Theory: the PPN parameter of Brans–Dicke theory, `γ = (1 + ω)/(2 + ω)`.

Checks:
* `gamma_minus_one`: `γ − 1 = −1/(2 + ω)`;
* `gr_within_error_bar`: general relativity (`γ = 1`) lies in the Cassini bar;
* `bd_within_iff`: for `ω > −2`, Brans–Dicke is inside the 1σ bar exactly when
  `1/(2 + ω) ≤ 2 × 10⁻⁶`; at 2σ (our widening, `[−2.5e-5, 6.7e-5]`) `ω = 40 000`
  is inside and `ω = 39 000` is outside;
* `dicke_omega6_excluded`: `ω = 6` gives `γ − 1 = −1/8`, far outside the bar;
* trace step: the `(∂φ)²` terms cancel and `(3 + 2ω) □φ = 8π T` (algebraic form);
* `G_eff φ₀ = (4 + 2ω)/(3 + 2ω) = 1 + 1/(3 + 2ω)`;
* worked example `ω = 6`: deflection `(1 + 7/8)/2 · 1.7505` between 1.641 and 1.642
  arcsec, perihelion factor `(1 + 2 · 7/8)/3 = 11/12`.
-/

namespace WikiPhysics.BransDicke

open WikiPhysics

noncomputable def gammaBD (ω : ℝ) : ℝ := (1 + ω) / (2 + ω)

theorem gamma_minus_one (ω : ℝ) (h : 2 + ω ≠ 0) : gammaBD ω - 1 = -(1 / (2 + ω)) := by
  unfold gammaBD; field_simp; ring

def cassini_bar : Bar := pm 2.1e-5 2.3e-5
def cassini2_bar : Bar := pm 2.1e-5 4.6e-5

axiom gm1 : ℝ
axiom gm1_in : cassini_bar.mem gm1

theorem gr_within_error_bar : cassini_bar.mem (1 - 1) := by
  constructor <;> norm_num [cassini_bar]

theorem bd_within_iff (ω : ℝ) (h : 0 < 2 + ω) :
    cassini_bar.mem (-(1 / (2 + ω))) ↔ 1 / (2 + ω) ≤ 2e-6 := by
  have hp : 0 < 1 / (2 + ω) := by positivity
  simp only [cassini_bar, pm]
  constructor
  · intro ⟨a, _⟩; linarith
  · intro hb; constructor <;> linarith

theorem omega_40000_inside_2sigma : cassini2_bar.mem (-(1 / (2 + 40000))) := by
  constructor <;> norm_num [cassini2_bar]

theorem omega_39000_outside_2sigma : ¬ cassini2_bar.mem (-(1 / (2 + 39000))) := by
  simp only [cassini2_bar, pm]; norm_num

theorem dicke_omega6_excluded : ¬ cassini_bar.mem (-(1 / (2 + 6))) := by
  simp only [cassini_bar, pm]; norm_num

/-- Trace step: from `−R = 8πT/φ − ω K/φ² − 3B/φ` and `R = ωK/φ² − 2ωB/φ`
(with `K = (∂φ)²`, `B = □φ`), the `K` terms cancel: `(3 + 2ω) B = 8π T`. -/
theorem trace_step (R T K B φ ω : ℝ) (hφ : φ ≠ 0)
    (h1 : -R = 8 * Real.pi * T / φ - ω * K / φ ^ 2 - 3 * B / φ)
    (h2 : R = ω * K / φ ^ 2 - 2 * ω * B / φ) :
    (3 + 2 * ω) * B = 8 * Real.pi * T := by
  have h3 : (3 + 2 * ω) * B / φ = 8 * Real.pi * T / φ := by
    have : (3 + 2 * ω) * B / φ = 3 * B / φ + 2 * ω * B / φ := by ring
    rw [this]; linarith
  have := congrArg (· * φ) h3
  simp only at this
  rwa [div_mul_cancel₀ _ hφ, div_mul_cancel₀ _ hφ] at this

theorem G_eff (ω : ℝ) (h : 3 + 2 * ω ≠ 0) :
    (4 + 2 * ω) / (3 + 2 * ω) = 1 + 1 / (3 + 2 * ω) := by
  field_simp; ring

theorem omega6_numbers : 1.641 < (1 + 7 / 8 : ℝ) / 2 * 1.7505 ∧
    (1 + 7 / 8 : ℝ) / 2 * 1.7505 < 1.642 ∧ (1 + 2 * (7 / 8) : ℝ) / 3 = 11 / 12 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.BransDicke
