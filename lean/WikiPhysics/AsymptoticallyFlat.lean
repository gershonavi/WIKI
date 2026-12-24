import WikiPhysics.Basic

/-!
# Asymptotically flat spacetime — the 1/r tail of the metric and the Cassini test

* Experimental axiom: PPN parameter γ from the Cassini Shapiro-delay experiment,
  γ − 1 = (2.1 ± 2.3) × 10⁻⁵ (Bertotti, Iess & Tortora 2003, Nature 425, 374).
  In an asymptotically flat metric g = η + h, the spatial part of the 1/r tail is
  h_ij = 2γ (GM/c²r) δ_ij; GR predicts γ = 1.
* Within: GR (γ − 1 = 0) lies inside the bar.
* Exclusion: a Brans–Dicke theory with ω = 40000, for which γ − 1 = −1/(2 + ω), is outside the
  1σ bar (the conventional Cassini bound ω > 40000 is quoted at 2σ; this is the 1σ statement).
* Algebra: isotropic Schwarzschild spatial factor (1 + M/2r)⁴ = 1 + 2M/r + O(1/r²), exhibited as
  an exact polynomial identity; numbers for the Sun: 2GM☉/(c² · 1 AU) ∈ (1.97, 1.98) × 10⁻⁸.
-/

namespace WikiPhysics.AsymptoticallyFlat

def cassini : Bar := ⟨2.1e-5 - 2.3e-5, 2.1e-5 + 2.3e-5⟩

axiom γm1 : ℝ
axiom γm1_measured : cassini.mem γm1

theorem gr_within_error_bar : cassini.mem 0 := by
  constructor <;> norm_num [cassini]

theorem brans_dicke_40000_excluded : ¬ cassini.mem (-1 / (2 + 40000)) := by
  rintro ⟨h, _⟩
  have h' : (2.1e-5 - 2.3e-5 : ℝ) ≤ -1 / (2 + 40000) := h
  norm_num at h'

theorem isotropic_expansion (x : ℝ) :
    (1 + x) ^ 4 = 1 + 4 * x + (6 * x ^ 2 + 4 * x ^ 3 + x ^ 4) := by ring

/-- With x = M/(2r): 4x = 2M/r, the O(1/r) tail; the rest is O(1/r²). -/
theorem tail_coefficient (M r : ℝ) : 4 * (M / (2 * r)) = 2 * M / r := by
  ring

theorem sun_at_earth :
    (1.97e-8 : ℝ) < 2 * 1.32712440018e20 / (299792458 ^ 2 * 1.495978707e11) ∧
      2 * 1.32712440018e20 / (299792458 ^ 2 * 1.495978707e11) < 1.98e-8 := by
  have hpos : (0 : ℝ) < 299792458 ^ 2 * 1.495978707e11 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; norm_num
  · rw [div_lt_iff₀ hpos]; norm_num

end WikiPhysics.AsymptoticallyFlat
