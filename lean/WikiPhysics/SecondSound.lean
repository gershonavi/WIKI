import WikiPhysics.Basic

/-!
# Second sound — קול שני

Checks of the derivations and worked numbers in the article.

* `relative_velocity_accel`: in the linearised two-fluid equations, with ∂j/∂t = −∇p,
  ∂v_s/∂t = s∇T − ∇p/ρ and j = ρ_s v_s + ρ_n v_n (ρ = ρ_s + ρ_n), the relative acceleration is
  ∂(v_n − v_s)/∂t = −(ρ/ρ_n) s ∇T. Gradients are represented by real numbers (one Fourier
  component / one direction), so this is the algebra of the elimination, not a PDE theorem.
* `entropy_rate`: ρ ∂s/∂t = −ρ s ∇·v_n + s ∇·j reduces to −s ρ_s ∇·(v_n − v_s).
* `second_sound_coefficient`: combining the two, (s ρ_s/ρ)(ρ/ρ_n) s = ρ_s s²/ρ_n, hence
  u₂² = ρ_s s² T/(ρ_n c).
* `phonon_ratio`: for the phonon gas (S ∝ T³/c³, ρ_n ∝ T⁴/c⁵ with the same prefactor) ρ_n = S T/c²;
  `phonon_limit`: then u₂² = S T/(3ρ_n) = c²/3.
* `cattaneo_speed`: with D = c²τ/3 (kinetic theory of a phonon gas), D/τ = c²/3 — the same speed.
* `u2_numeric`: c/√3 for c = 238.3 m/s lies between 137.5 and 137.6 m/s.
* `resonator`: f = u₂/(2L) = 1000 Hz for u₂ = 20 m/s, L = 1 cm; `pulse_vs_diffusion`: 0.5 ms
  transit versus L²/D ≈ 0.9 s for copper (D = 1.11e-4 m²/s, approximate).
* `bismuth_ratio`: the measured bismuth second-sound speed 780 ± 50 m/s (published bar) is
  carried as an axiom; the theorem only checks the transit time of a 1 mm sample, 1.20–1.37 μs,
  for every value inside the bar.

The helium data (c = 238.3 m/s, ρ ≈ 145 kg/m³) and the copper diffusivity are approximate values
quoted in the article; the phonon-gas ρ_n/ρ at 0.5 K (7.6e-6) is not evaluated in Lean.
No theorem derives the bismuth value: it is an experimental axiom used for the transit-time check.
-/

namespace WikiPhysics.SecondSound

/-- Relative acceleration of the two components (one Fourier component, gradients as numbers). -/
theorem relative_velocity_accel (ρs ρn s gT gp : ℝ) (hn : ρn ≠ 0) (hρ : ρs + ρn ≠ 0) :
    let ρ := ρs + ρn
    let aj := -gp                       -- ∂j/∂t
    let as := s * gT - gp / ρ           -- ∂v_s/∂t
    let an := (aj - ρs * as) / ρn       -- from j = ρ_s v_s + ρ_n v_n
    an - as = -(ρ / ρn) * s * gT := by
  intro ρ aj as an
  simp only [ρ, aj, as, an]
  first | (field_simp; ring) | field_simp

/-- Entropy equation: ρ ∂s/∂t = −ρ s div v_n + s div j with div j = ρ_s div v_s + ρ_n div v_n. -/
theorem entropy_rate (ρs ρn s dvs dvn : ℝ) :
    -(ρs + ρn) * s * dvn + s * (ρs * dvs + ρn * dvn) = -(s * ρs) * (dvn - dvs) := by
  ring

/-- The coefficient of ∇²T in ∂²s/∂t². -/
theorem second_sound_coefficient (ρs ρn s : ℝ) (hn : ρn ≠ 0) (hρ : ρs + ρn ≠ 0) :
    (s * ρs / (ρs + ρn)) * ((ρs + ρn) / ρn) * s = ρs * s ^ 2 / ρn := by
  first | (field_simp; ring) | field_simp

/-- With δs = (c/T) δT, the wave equation for T has speed² ρ_s s² T/(ρ_n c). -/
theorem u2_sq (ρs ρn s T c : ℝ) (hc : c ≠ 0) (hT : T ≠ 0) (hn : ρn ≠ 0) :
    (ρs * s ^ 2 / ρn) / (c / T) = ρs * s ^ 2 * T / (ρn * c) := by
  first | (field_simp; ring) | field_simp

/-- Phonon gas: S = A T³/c³ and ρ_n = A T⁴/c⁵ (same A = 2π² k_B⁴/(45 ħ³)) give ρ_n = S T/c². -/
theorem phonon_ratio (A T c : ℝ) (hc : c ≠ 0) :
    A * T ^ 4 / c ^ 5 = (A * T ^ 3 / c ^ 3) * T / c ^ 2 := by
  first | (field_simp; ring) | field_simp

/-- Low-temperature limit (ρ_s → ρ, c_p = 3S/ρ): u₂² = S T/(3 ρ_n) = c²/3. -/
theorem phonon_limit (S T c : ℝ) (hS : S ≠ 0) (hT : T ≠ 0) (hc : c ≠ 0) :
    S * T / (3 * (S * T / c ^ 2)) = c ^ 2 / 3 := by
  first | (field_simp; ring) | field_simp

/-- Cattaneo (telegraph) equation with D = c²τ/3: speed² D/τ = c²/3. -/
theorem cattaneo_speed (c τ : ℝ) (hτ : τ ≠ 0) : (c ^ 2 * τ / 3) / τ = c ^ 2 / 3 := by
  first | (field_simp; ring) | field_simp

theorem u2_numeric :
    (137.5 : ℝ) < 238.3 / Real.sqrt 3 ∧ 238.3 / Real.sqrt 3 < (137.6 : ℝ) := by
  have l : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt 3 < (1.7321 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < Real.sqrt 3 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem resonator : (20 : ℝ) / (2 * 0.01) = 1000 := by norm_num

theorem pulse_vs_diffusion :
    (0.01 : ℝ) / 20 = 0.0005 ∧ (0.90 : ℝ) < 0.01 ^ 2 / 1.11e-4 ∧ (0.01 : ℝ) ^ 2 / 1.11e-4 < 0.91 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

axiom u2_Bi : ℝ
/-- Bismuth, 1.2–4.0 K (1972): 780 ± 50 m/s, the published bar. -/
axiom u2_Bi_bar : (pm 780 50).mem u2_Bi

/-- Transit time through 1 mm for every speed in the bar: between 1.20 and 1.37 μs. -/
theorem bismuth_ratio : (1.20e-6 : ℝ) < 1e-3 / u2_Bi ∧ 1e-3 / u2_Bi < (1.37e-6 : ℝ) := by
  obtain ⟨h1, h2⟩ := u2_Bi_bar
  norm_num at h1 h2
  have hp : 0 < u2_Bi := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.SecondSound
