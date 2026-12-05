import WikiPhysics.Basic

/-!
# Fluctuation–dissipation theorem

Checks for the Hebrew article "משפט תנודה-פיזור":

* overdamped bead in a harmonic trap: autocorrelation `A(t) = (kT/κ) e^{-t/τ}`, response
  `χ(t) = (1/γ) e^{-t/τ}`, `τ = γ/κ`; the classical FDT `χ(t) = -β A'(t)` holds;
* Langevin equation: equipartition `⟨v²⟩ = kT/m` fixes the noise strength `2γkT`, and the
  Einstein relation `D = kT/γ`;
* Stokes–Einstein for a 1 μm bead in water at 300 K: `D` between 4.39 and 4.40 × 10⁻¹³ m²/s;
* Johnson noise: 1 kΩ, 300 K, 10 kHz gives `⟨V²⟩ = 4RkTΔν` with rms 0.40–0.41 μV;
  integrating `4RkT/(1+(2πνRC)²)` over all frequencies gives `kT/C` (the algebraic step),
  64 μV for 1 pF at 300 K;
* quantum: `ħω = kT` at 300 K is at 6.25 THz; the Bose factor satisfies
  `n + 1 = e^{βħω} n`, the detailed-balance asymmetry of the spectrum.
-/

namespace WikiPhysics.FluctuationDissipation

open WikiPhysics

/-- Classical FDT for the trap: `-β d/dt[(kT/κ) e^{-t/τ}] = (1/γ) e^{-t/τ}` with `τ = γ/κ`
and `β = 1/kT`. -/
theorem trap_fdt (kT κ γ t : ℝ) (hk : kT ≠ 0) (hκ : κ ≠ 0) (hγ : γ ≠ 0) :
    HasDerivAt (fun s => kT / κ * Real.exp (-(s / (γ / κ))))
      (-(kT / κ) / (γ / κ) * Real.exp (-(t / (γ / κ)))) t ∧
    -(1 / kT) * (-(kT / κ) / (γ / κ) * Real.exp (-(t / (γ / κ)))) =
      1 / γ * Real.exp (-(t / (γ / κ))) := by
  constructor
  · have h1 : HasDerivAt (fun s => -(s / (γ / κ))) (-(1 / (γ / κ))) t :=
      ((hasDerivAt_id' t).div_const (γ / κ)).neg
    have h2 := ((Real.hasDerivAt_exp _).comp t h1).const_mul (kT / κ)
    exact h2.congr_deriv (by ring)
  · field_simp <;> ring

/-- Equipartition for the Langevin velocity: the stationary variance of
`m dv = -γ v dt + √(2Γ) dW` is `Γ/(γ m)`; it equals `kT/m` exactly when `Γ = γ kT`. -/
theorem langevin_noise (Γ γ m kT : ℝ) (hγ : γ ≠ 0) (hm : m ≠ 0) :
    Γ / (γ * m) = kT / m ↔ Γ = γ * kT := by
  constructor
  · intro h
    rw [div_eq_div_iff (mul_ne_zero hγ hm) hm] at h
    have h' : Γ * m = (γ * kT) * m := by linarith
    exact mul_right_cancel₀ hm h'
  · intro h
    rw [h]
    field_simp <;> ring

/-- Stokes–Einstein: `D = kT/(6πηa)` for `a = 0.5 μm`, `η = 1.0 mPa·s`, `T = 300 K`. -/
theorem stokes_einstein :
    4.39e-13 < kB * 300 / (6 * Real.pi * 1.0e-3 * 0.5e-6) ∧
      kB * 300 / (6 * Real.pi * 1.0e-3 * 0.5e-6) < 4.40e-13 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hd : 0 < 6 * Real.pi * 1.0e-3 * 0.5e-6 := by positivity
  simp only [kB]
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- Johnson noise of 1 kΩ at 300 K over 10 kHz: `⟨V²⟩` between `0.40²` and `0.41²` μV². -/
theorem johnson_example :
    (0.40e-6 : ℝ) ^ 2 < 4 * 1000 * kB * 300 * 1.0e4 ∧ 4 * 1000 * kB * 300 * 1.0e4 < (0.41e-6 : ℝ) ^ 2 := by
  norm_num [kB]

/-- The RC filter: `∫₀^∞ dν/(1+(2πνRC)²) = 1/(4RC)`, so the total noise `4RkT/(4RC) = kT/C`
— independent of `R`. -/
theorem ktc (R kT C : ℝ) (hR : R ≠ 0) (hC : C ≠ 0) : 4 * R * kT * (1 / (4 * R * C)) = kT / C := by
  field_simp <;> ring

/-- The antiderivative used above: `d/dν [arctan(2πνRC)/(2πRC)] = 1/(1+(2πνRC)²)`. -/
theorem lorentz_antideriv (a ν : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun x => Real.arctan (a * x) / a) (1 / (1 + (a * ν) ^ 2)) ν := by
  have h1 : HasDerivAt (fun x => a * x) (a * 1) ν := (hasDerivAt_id' ν).const_mul a
  have h2 := (h1.arctan).div_const a
  have hpos : 1 + (a * ν) ^ 2 ≠ 0 := by positivity
  exact h2.congr_deriv (by field_simp <;> ring)

/-- `kT/C` noise: 1 pF at 300 K gives an rms voltage between 64 and 65 μV. -/
theorem ktc_example : (64e-6 : ℝ) ^ 2 < kB * 300 / 1e-12 ∧ kB * 300 / 1e-12 < (65e-6 : ℝ) ^ 2 := by
  norm_num [kB]

/-- `ħω = kT` at 300 K happens at the frequency `kT/h`, between 6.25 and 6.26 THz. -/
theorem crossover_300K : 6.25e12 < kB * 300 / h ∧ kB * 300 / h < 6.26e12 := by
  norm_num [kB, h]

/-- Bose–Einstein factor: `n + 1 = e^{x} n` with `n = 1/(e^x - 1)` — the ratio of emission
to absorption noise, `S(ω)/S(-ω) = e^{βħω}`. -/
theorem bose_ratio (x : ℝ) (hx : 0 < x) :
    1 / (Real.exp x - 1) + 1 = Real.exp x * (1 / (Real.exp x - 1)) := by
  have : x + 1 < Real.exp x := Real.add_one_lt_exp hx.ne'
  have hne : Real.exp x - 1 ≠ 0 := by linarith
  field_simp <;> ring

/-- Symmetrized: `n + 1/2 = ½ coth(x/2)`, written with exponentials:
`1/(e^x - 1) + 1/2 = (e^x + 1)/(2(e^x - 1))`. -/
theorem bose_half (x : ℝ) (hx : 0 < x) :
    1 / (Real.exp x - 1) + 1 / 2 = (Real.exp x + 1) / (2 * (Real.exp x - 1)) := by
  have : x + 1 < Real.exp x := Real.add_one_lt_exp hx.ne'
  have hne : Real.exp x - 1 ≠ 0 := by linarith
  field_simp <;> ring

end WikiPhysics.FluctuationDissipation
