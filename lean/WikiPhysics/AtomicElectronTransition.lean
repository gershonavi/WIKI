import WikiPhysics.Basic

/-!
# Atomic electron transition — lifetime of hydrogen 2p (Lyman-α)

* Exact SI: h = 6.62607015 × 10⁻³⁴ J s, c = 299 792 458 m/s.
  CODATA values taken as given: α = 7.2973525693 × 10⁻³, mₑ = 9.1093837015 × 10⁻³¹ kg.
* Theory (dipole approximation, Fermi golden rule / Einstein A coefficient):
  A(2p → 1s) = (2/3)⁸ α⁵ mₑc²/ħ, so τ = 1/A = h / ((2/3)⁸ α⁵ · 2π mₑ c²)
  (infinite nuclear mass). `lifetime_bounds`: τ ∈ [1.595, 1.596] ns.
* Experimental axiom: measured 2p lifetime 1.60 ± 0.01 ns (beam-foil, Bickel & Bashkin 1967).
* `lifetime_within`: theory inside the bar.
* `classical_excluded`: the classical radiative collapse time of a Bohr orbit,
  a₀³/(4 rₑ² c) ≈ 1.56 × 10⁻¹¹ s (a₀, rₑ taken as given), is excluded.
-/

namespace WikiPhysics.AtomicElectronTransition

def hP : ℝ := 6.62607015e-34
def cL : ℝ := 299792458
def alpha : ℝ := 7.2973525693e-3
def me : ℝ := 9.1093837015e-31

noncomputable def tau2p : ℝ := hP / ((2 / 3 : ℝ) ^ 8 * alpha ^ 5 * (2 * Real.pi) * me * cL ^ 2)

theorem lifetime_bounds : (1.595e-9 : ℝ) ≤ tau2p ∧ tau2p ≤ 1.596e-9 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hq : 0 < (2 / 3 : ℝ) ^ 8 * alpha ^ 5 * (2 * Real.pi) * me * cL ^ 2 := by
    unfold alpha me cL; have := Real.pi_pos; positivity
  unfold tau2p
  constructor
  · rw [le_div_iff₀ hq]; unfold hP alpha me cL; nlinarith
  · rw [div_le_iff₀ hq]; unfold hP alpha me cL; nlinarith

def lifetimeBar : Bar := ⟨1.60e-9 - 0.01e-9, 1.60e-9 + 0.01e-9⟩
axiom tauMeas : ℝ
axiom tauMeas_measured : lifetimeBar.mem tauMeas

theorem lifetime_within : lifetimeBar.mem tau2p := by
  obtain ⟨l, u⟩ := lifetime_bounds
  unfold lifetimeBar; constructor <;> norm_num <;> linarith

noncomputable def classicalCollapse : ℝ :=
  (5.29177210903e-11 : ℝ) ^ 3 / (4 * (2.8179403262e-15 : ℝ) ^ 2 * cL)

theorem classical_excluded : ¬ lifetimeBar.mem classicalCollapse := by
  rintro ⟨h, -⟩
  have h' : (1.60e-9 - 0.01e-9 : ℝ) ≤ classicalCollapse := h
  unfold classicalCollapse cL at h'
  rw [le_div_iff₀ (by norm_num)] at h'
  norm_num at h'

end WikiPhysics.AtomicElectronTransition
