import WikiPhysics.Basic

/-!
# Doping (semiconductor) (סימום (מוליכים למחצה))

Checks of the worked examples of the article.

* **Charge neutrality** with full ionisation: `n = D/2 + √(D²/4 + n_i²)` (with `D = N_D − N_A`)
  solves `n² − D n − n_i² = 0`, i.e. `n − n_i²/n = D` together with `n p = n_i²`.
* **Mass action** examples: `(10¹⁰)²/10¹⁶ = 10⁴`; the compensated sample has net `6 × 10¹⁵`.
* **Conductivity** `σ = q n μ`: intrinsic Si (`n = p = 10¹⁰ cm⁻³`, `μ_n + μ_p = 1850`)
  gives a resistivity between `3.3 × 10⁵` and `3.4 × 10⁵ Ω·cm`; `n = 10¹⁶`, `μ = 1250`
  gives between 0.49 and 0.50 Ω·cm.
* **Hydrogenic donor** in Si (`m* = 0.26`, `ε_r = 11.7`): binding `13.6057 · 0.26/11.7²` eV
  between 0.0258 and 0.0259 eV, Bohr radius `0.0529 · 11.7/0.26` nm between 2.38 and 2.39 nm.
* **Mott criterion** `n_c^{1/3} a = 0.26` with `a = 2.38 nm`: `n_c` between `1.2 × 10¹⁸` and
  `1.4 × 10¹⁸ cm⁻³`.
* **Neutron transmutation doping**: `30 + 1 = 31` nucleons, `Z: 14 → 15`.

**Experimental axiom**: the binding energy of shallow donors in GaAs, `5.85 meV`, with a bar of
`± 0.05 meV` that is *ours* (value quoted from memory; the chemical shifts of Si, Ge, S donors
are within it). The hydrogenic estimate `13.6057 eV · 0.067/12.9²` ≈ 5.48 meV is **not** in the bar;
we prove it lies within 8 % of every value in the bar (`hydrogenic_within_eight_percent`)
and outside the bar (`hydrogenic_outside_error_bar`): the simple model misses polaron and
non-parabolicity corrections.
-/

namespace WikiPhysics.SemiconductorDoping

open WikiPhysics

theorem neutrality_root (D ni : ℝ) :
    (D / 2 + Real.sqrt (D ^ 2 / 4 + ni ^ 2)) ^ 2 - D * (D / 2 + Real.sqrt (D ^ 2 / 4 + ni ^ 2))
      - ni ^ 2 = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ D ^ 2 / 4 + ni ^ 2 by positivity)
  nlinarith [hs]

theorem mass_action : (1e10 : ℝ) ^ 2 / 1e16 = 1e4 := by norm_num
theorem compensated_net : (1e16 : ℝ) - 4e15 = 6e15 := by norm_num

noncomputable def rhoIntrinsic : ℝ := 1 / (1.602176634e-19 * 1e10 * 1850)
noncomputable def rhoDoped : ℝ := 1 / (1.602176634e-19 * 1e16 * 1250)

theorem rhoIntrinsic_bounds : 3.3e5 < rhoIntrinsic ∧ rhoIntrinsic < 3.4e5 := by
  unfold rhoIntrinsic; constructor <;> norm_num
theorem rhoDoped_bounds : 0.49 < rhoDoped ∧ rhoDoped < 0.50 := by
  unfold rhoDoped; constructor <;> norm_num

noncomputable def EdSi : ℝ := 13.6057 * 0.26 / 11.7 ^ 2
noncomputable def aSi : ℝ := 0.0529 * 11.7 / 0.26

theorem EdSi_bounds : 0.0258 < EdSi ∧ EdSi < 0.0259 := by
  unfold EdSi; constructor <;> norm_num
theorem aSi_bounds : 2.38 < aSi ∧ aSi < 2.39 := by
  unfold aSi; constructor <;> norm_num

/-- Mott density in cm⁻³ for `a = 2.38 nm = 2.38 × 10⁻⁷ cm`. -/
noncomputable def mott : ℝ := (0.26 / 2.38e-7) ^ 3
theorem mott_bounds : 1.2e18 < mott ∧ mott < 1.4e18 := by
  unfold mott; constructor <;> norm_num

theorem ntd_bookkeeping : (30 : ℕ) + 1 = 31 ∧ (14 : ℕ) + 1 = 15 := by decide

/-! ## Shallow donors in GaAs -/

/-- Hydrogenic estimate in meV. -/
noncomputable def EdGaAs : ℝ := 13605.7 * 0.067 / 12.9 ^ 2

theorem EdGaAs_bounds : 5.47 < EdGaAs ∧ EdGaAs < 5.48 := by
  unfold EdGaAs; constructor <;> norm_num

axiom donorGaAs : ℝ
/-- `5.85 ± 0.05 meV` (our bar). -/
axiom donorGaAs_bar : (pm 5.85 0.05).mem donorGaAs

theorem hydrogenic_within_eight_percent : |EdGaAs - donorGaAs| < 0.08 * donorGaAs := by
  obtain ⟨a1, a2⟩ := donorGaAs_bar
  obtain ⟨b1, b2⟩ := EdGaAs_bounds
  rw [abs_lt]; constructor <;> linarith

theorem hydrogenic_outside_error_bar : ¬ (pm 5.85 0.05).mem EdGaAs := by
  obtain ⟨b1, b2⟩ := EdGaAs_bounds
  unfold pm Bar.mem; intro h; linarith [h.1]

end WikiPhysics.SemiconductorDoping
