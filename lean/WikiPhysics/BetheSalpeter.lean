import WikiPhysics.Basic

/-!
# Bethe–Salpeter equation — positronium checks and a solvable toy kernel

The Bethe–Salpeter equation itself is an integral equation for a bound-state amplitude. It is not
formalised here. What is checked are the numbers in the article that come out of it.

* Experimental axioms:
  - the fine-structure constant α = 7.2973525643 × 10⁻³, with *our* bar ± 0.5 × 10⁻¹¹ (wider
    than CODATA);
  - the positronium ground-state hyperfine interval, 203.38910 ± 0.00074 GHz (Ritter et al. 1984);
  - the positronium 1S–2S interval, 1 233 607 216.4 ± 3.2 MHz (Fee et al. 1993).
  The Rydberg frequency cR∞ = 3.2898419603 × 10⁶ GHz is taken as given.
* `hfs_one_loop_within_error_bar`: the hyperfine interval from the Bethe–Salpeter kernel to one
  loop (Karplus–Klein), ν = α² cR∞ (7/6 − (α/π)(16/9 + ln 2)), lies within ± 0.01 GHz of the
  measurement for every α in the bar. That ± 0.01 GHz is *our* widened bar (about 5 × 10⁻⁵ of the
  value): it stands for the higher-order terms of order α² ln α left out of the formula, which are
  larger than the experimental error. With the experimental bar alone the check would fail.
* `hfs_leading_excluded`: the leading-order value 7/6 α² cR∞ (about 204.39 GHz) is outside even
  that widened bar, so the one-loop part of the kernel is needed.
* `bohr_1s2s_within_relative`: the non-relativistic (Schrödinger, reduced mass m/2) value
  3/8 cR∞ is within a relative 10⁻⁴ of the measured 1S–2S interval. That 10⁻⁴ is again *our* bar,
  the size of the α² relativistic and recoil effects. `bohr_1s2s_excluded` shows it is not inside
  the experimental bar.
* `toy_bound_state`: for the contact kernel in 1+1 dimensions, the bound-state condition is
  2θ/sin 2θ = 4πm²/λ with M = 2m sin θ. At θ = π/4 the left side is π/2, so λ = 8m² gives
  M = √2 m. No experiment here.
-/

namespace WikiPhysics.BetheSalpeter

/-- Rydberg frequency in GHz (taken as given). -/
def cR : ℝ := 3.2898419603e6

def barAlpha : Bar := ⟨7.29735256e-3, 7.29735257e-3⟩
axiom alpha : ℝ
axiom alpha_measured : barAlpha.mem alpha

/-- Measured positronium hyperfine interval (GHz). -/
def barHFS : Bar := pm 203.38910 0.00074
axiom nuHFS : ℝ
axiom nuHFS_measured : barHFS.mem nuHFS

/-- Our widened bar for the one-loop theory: ± 0.01 GHz around the measurement. -/
def barHFSwide : Bar := pm 203.38910 0.01

/-- Measured positronium 1S–2S interval (GHz). -/
def bar1S2S : Bar := pm 1233607.2164 0.0032
axiom nu1S2S : ℝ
axiom nu1S2S_measured : bar1S2S.mem nu1S2S

noncomputable def nuOneLoop (a : ℝ) : ℝ :=
  a ^ 2 * cR * (7 / 6 - a / Real.pi * (16 / 9 + Real.log 2))

noncomputable def nuLeading (a : ℝ) : ℝ := 7 / 6 * a ^ 2 * cR

noncomputable def nuBohr : ℝ := 3 / 8 * cR

theorem hfs_one_loop_within_error_bar (a : ℝ) (ha : barAlpha.mem a) :
    barHFSwide.mem (nuOneLoop a) := by
  obtain ⟨h1, h2⟩ := ha
  norm_num [barAlpha] at h1 h2
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hpos : 0 < Real.pi := Real.pi_pos
  have q1 : (0.0023228 : ℝ) < a / Real.pi := by
    rw [lt_div_iff₀ hpos]; nlinarith
  have q2 : a / Real.pi < (0.0023229 : ℝ) := by
    rw [div_lt_iff₀ hpos]; nlinarith
  have t1 : (0.0023228 : ℝ) * (16 / 9 + 0.6931471803) < a / Real.pi * (16 / 9 + Real.log 2) := by
    have : (0 : ℝ) < 16 / 9 + 0.6931471803 := by norm_num
    nlinarith
  have t2 : a / Real.pi * (16 / 9 + Real.log 2) < (0.0023229 : ℝ) * (16 / 9 + 0.6931471808) := by
    have : (0 : ℝ) < a / Real.pi := by linarith
    nlinarith
  have A1 : (175.1885 : ℝ) < a ^ 2 * cR := by
    unfold cR; nlinarith [mul_le_mul h1 h1 (by norm_num) (by linarith)]
  have A2 : a ^ 2 * cR < (175.1886 : ℝ) := by
    unfold cR; nlinarith [mul_le_mul h2 h2 (by linarith) (by norm_num)]
  set A := a ^ 2 * cR with hA
  set T := a / Real.pi * (16 / 9 + Real.log 2) with hT
  have B1 : (1.16092 : ℝ) < 7 / 6 - T := by norm_num at t2 ⊢; linarith
  have B2 : 7 / 6 - T < (1.16093 : ℝ) := by norm_num at t1 ⊢; linarith
  unfold nuOneLoop
  rw [← hA, ← hT]
  norm_num [barHFSwide, pm]
  constructor <;> nlinarith

theorem hfs_leading_excluded (a : ℝ) (ha : barAlpha.mem a) :
    ¬ barHFSwide.mem (nuLeading a) := by
  obtain ⟨h1, h2⟩ := ha
  norm_num [barAlpha] at h1 h2
  unfold nuLeading cR
  rintro ⟨-, h⟩
  norm_num [barHFSwide, pm] at h
  nlinarith [mul_le_mul h1 h1 (by norm_num) (by linarith)]

theorem bohr_1s2s_within_relative :
    1233607.2164 * (1 - 1e-4) < nuBohr ∧ nuBohr < (1233607.2164 : ℝ) * (1 + 1e-4) := by
  unfold nuBohr cR; norm_num

theorem bohr_1s2s_excluded : ¬ bar1S2S.mem nuBohr := by
  unfold nuBohr cR
  rintro ⟨-, h⟩
  norm_num [bar1S2S, pm] at h

/-- Toy model: at θ = π/4 the bubble function 2θ / sin 2θ equals π/2. -/
theorem toy_bound_state : 2 * (Real.pi / 4) / Real.sin (2 * (Real.pi / 4)) = Real.pi / 2 := by
  have : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [this, Real.sin_pi_div_two]; ring

/-- With 2θ / sin 2θ = π/2 the coupling is λ = 4πm² / (π/2) = 8m². -/
theorem toy_coupling (m : ℝ) : 4 * Real.pi * m ^ 2 / (Real.pi / 2) = 8 * m ^ 2 := by
  have hp : Real.pi / 2 ≠ 0 := by positivity
  rw [div_eq_iff hp]; ring

end WikiPhysics.BetheSalpeter
