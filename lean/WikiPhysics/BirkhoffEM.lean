import WikiPhysics.Basic

/-!
# Birkhoff's theorem in electromagnetism — spherically symmetric fields are static

A spherically symmetric field is radial, E = E(r,t) r̂, and its curl vanishes. The source-free
Maxwell equations then force ∂E/∂t = 0 and ∂B/∂t = 0. Gauss's law outside the sources,
(1/r²) ∂(r²E)/∂r = 0, gives E = Q/(4πε₀r²): the only spherically symmetric field is the static
Coulomb field, so there is no monopole radiation.

* Experimental axiom: the vacuum permittivity ε₀ = 8.8541878128(13) × 10⁻¹² F/m (CODATA 2018;
  since 2019 it is a measured quantity). Everything numerical below is propagation of ε₀.
* `coulomb_divergence_free`: r² · (C/r²) = C for r ≠ 0, so ∂(r²E)/∂r = 0 for E = C/r².
* `coulomb_field_1m`: Q = 1 nC gives a field Q/(4πε₀ · 1²) between 8.987 and 8.988 V/m.
* `field_energy`: the field energy outside a sphere of radius R is Q²/(8πε₀R); for Q = 1 nC it is
  between 4.493 × 10⁻⁷ and 4.494 × 10⁻⁷ J at R = 1 cm, and exactly half of that at R = 2 cm.
-/

namespace WikiPhysics.BirkhoffEM

def barEps0 : Bar := pm 8.8541878128e-12 0.0000000013e-12
axiom eps0 : ℝ
axiom eps0_measured : barEps0.mem eps0

theorem coulomb_divergence_free (C r : ℝ) (hr : r ≠ 0) : r ^ 2 * (C / r ^ 2) = C := by
  field_simp

theorem coulomb_field_1m (e : ℝ) (he : barEps0.mem e) :
    8.987 < 1e-9 / (4 * Real.pi * e * 1 ^ 2) ∧ 1e-9 / (4 * Real.pi * e * 1 ^ 2) < 8.988 := by
  obtain ⟨h1, h2⟩ := he
  norm_num [barEps0, pm] at h1 h2
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hpos : 0 < 4 * Real.pi * e * 1 ^ 2 := by
    have : 0 < e := by linarith
    positivity
  have m1 : Real.pi * e < 3.141593 * 8.8541878141e-12 := by
    calc Real.pi * e < 3.141593 * e := by nlinarith
      _ ≤ 3.141593 * 8.8541878141e-12 := by nlinarith
  have m2 : 3.141592 * 8.8541878115e-12 < Real.pi * e := by
    calc (3.141592 : ℝ) * 8.8541878115e-12 ≤ 3.141592 * e := by nlinarith
      _ < Real.pi * e := by nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem field_energy (e : ℝ) (he : barEps0.mem e) :
    4.493e-7 < (1e-9) ^ 2 / (8 * Real.pi * e * 0.01) ∧
    (1e-9) ^ 2 / (8 * Real.pi * e * 0.01) < 4.494e-7 ∧
    (1e-9) ^ 2 / (8 * Real.pi * e * 0.02) = (1e-9) ^ 2 / (8 * Real.pi * e * 0.01) / 2 := by
  obtain ⟨h1, h2⟩ := he
  norm_num [barEps0, pm] at h1 h2
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have epos : 0 < e := by linarith
  have hpos : 0 < 8 * Real.pi * e * 0.01 := by positivity
  have m1 : Real.pi * e < 3.141593 * 8.8541878141e-12 := by
    calc Real.pi * e < 3.141593 * e := by nlinarith
      _ ≤ 3.141593 * 8.8541878141e-12 := by nlinarith
  have m2 : 3.141592 * 8.8541878115e-12 < Real.pi * e := by
    calc (3.141592 : ℝ) * 8.8541878115e-12 ≤ 3.141592 * e := by nlinarith
      _ < Real.pi * e := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith
  · have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    have he' : e ≠ 0 := epos.ne'
    field_simp <;> ring

end WikiPhysics.BirkhoffEM
