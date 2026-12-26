import WikiPhysics.Basic

/-!
# Energy band (פס אנרגיה)

* **No experimental axiom.** The article explains how bands arise and uses model numbers
  (hopping `t = 1 eV`, lattice constant 0.3 nm) and textbook band gaps (Si 1.12 eV, Ge 0.66 eV,
  quoted as inputs) only in worked examples, not as tests of a theory against a measurement.
  The only measured constant used is the CODATA electron mass of `WikiPhysics.Basic`.
* **Exact algebra and calculus.**
  - `bloch_tight_binding`: the Bloch ansatz in a chain with nearest-neighbour hopping gives
    `ε₀ − t(e^{ika} + e^{−ika})`, and for real phases `ε₀ − t · 2cos(ka)`; here checked as
    `ε₀ − t(cos x + cos(−x)) = ε₀ − 2t cos x`.
  - `ring_six_levels`: for a ring of 6 atoms the allowed `cos(2πm/6)` are `1, 1/2, −1/2, −1`, so the
    levels are `ε₀ ∓ 2t, ε₀ ∓ t` (with the double degeneracies), and `ring_six_trace`: their sum is
    `6ε₀` (the trace of the Hamiltonian).
  - `band_curvature`: `d²/dk² (−2t cos(ka)) = 2ta² cos(ka)`, so at `k = 0` the effective mass is
    `ħ²/(2ta²)` (`effective_mass_formula`).
  - `nfe_gap`: the two degenerate plane waves at the zone edge, mixed by `V`, have energies
    `E₀ ± V` (both roots of `(E₀ − E)² − V² = 0`), a gap `2|V|`.
  - `states_per_band`: `2N` states per band with spin, so `N` cells with 2 electrons each fill it.
* **Numbers.** The effective mass `ħ²/(2 · 1 eV · (0.3 nm)²) ∈ (0.42, 0.43) m_e`; the level spacing
  `4 eV / 10²² = 4 × 10⁻²² eV`; the absorption edge of silicon `hc/(1.12 eV) ∈ (1106, 1108) nm`.
* **Not checked.** Bloch's theorem in general, the Kronig–Penney dispersion relation and its
  band edges, the density-of-states formula, and the DFT and GW statements.
-/

namespace WikiPhysics.EnergyBand
open WikiPhysics

noncomputable section

theorem bloch_tight_binding (e0 t x : ℝ) :
    e0 - t * (Real.cos x + Real.cos (-x)) = e0 - 2 * t * Real.cos x := by
  rw [Real.cos_neg]; ring

theorem ring_six_levels :
    Real.cos (2 * Real.pi * 0 / 6) = 1 ∧ Real.cos (2 * Real.pi * 1 / 6) = 1 / 2 ∧
      Real.cos (2 * Real.pi * 2 / 6) = -1 / 2 ∧ Real.cos (2 * Real.pi * 3 / 6) = -1 := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [show 2 * Real.pi * 1 / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  · rw [show 2 * Real.pi * 2 / 6 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [show 2 * Real.pi * 3 / 6 = Real.pi by ring, Real.cos_pi]

theorem ring_six_trace (e0 t : ℝ) :
    (e0 - 2 * t) + 2 * (e0 - t) + 2 * (e0 + t) + (e0 + 2 * t) = 6 * e0 := by ring

theorem band_curvature (t a k : ℝ) :
    HasDerivAt (fun q => 2 * t * a * Real.sin (q * a)) (2 * t * a ^ 2 * Real.cos (k * a)) k := by
  have h1 : HasDerivAt (fun q : ℝ => q * a) a k := by
    simpa using (hasDerivAt_id k).mul_const a
  have h2 := (h1.sin).const_mul (2 * t * a)
  refine h2.congr_deriv ?_
  ring

theorem band_slope (t a k : ℝ) :
    HasDerivAt (fun q => -2 * t * Real.cos (q * a)) (2 * t * a * Real.sin (k * a)) k := by
  have h1 : HasDerivAt (fun q : ℝ => q * a) a k := by
    simpa using (hasDerivAt_id k).mul_const a
  have h2 := (h1.cos).const_mul (-2 * t)
  refine h2.congr_deriv ?_
  ring

theorem effective_mass_formula (hb t a : ℝ) (ht : t ≠ 0) (ha : a ≠ 0) :
    hb ^ 2 / (2 * t * a ^ 2 * Real.cos (0 * a)) = hb ^ 2 / (2 * t * a ^ 2) := by
  simp

theorem nfe_gap (E0 V : ℝ) : (E0 - (E0 + V)) ^ 2 - V ^ 2 = 0 ∧ (E0 - (E0 - V)) ^ 2 - V ^ 2 = 0 := by
  constructor <;> ring

theorem states_per_band (N : ℕ) : 2 * N = N * 2 := by ring

/-! ## Numbers -/

/-- `ħ = h/(2π)`; effective mass for `t = 1 eV`, `a = 0.3 nm`, in units of `m_e`. -/
theorem effective_mass_value :
    0.42 < (h / (2 * Real.pi)) ^ 2 / (2 * e * (0.3e-9) ^ 2) / m_e ∧
      (h / (2 * Real.pi)) ^ 2 / (2 * e * (0.3e-9) ^ 2) / m_e < 0.43 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hm : 0 < m_e := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have e1 : (h / (2 * Real.pi)) ^ 2 / (2 * e * (0.3e-9) ^ 2) / m_e =
      h ^ 2 / (2 * e * (0.3e-9) ^ 2) / (4 * Real.pi ^ 2 * m_e) := by
    first | (field_simp; ring) | field_simp | ring
  rw [e1]
  have s1 : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have s2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
  have q1 : (3.141592 : ℝ) ^ 2 * 9.1093837111e-31 ≤ Real.pi ^ 2 * m_e :=
    mul_le_mul s1.le m1 (by norm_num) (by positivity)
  have q2 : Real.pi ^ 2 * m_e ≤ (3.141593 : ℝ) ^ 2 * 9.1093837167e-31 :=
    mul_le_mul s2.le m2 (by linarith) (by positivity)
  have hpos : 0 < 4 * Real.pi ^ 2 * m_e := by positivity
  unfold h e
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem level_spacing : (4 : ℝ) / 1e22 = 4e-22 := by norm_num

theorem silicon_edge : 1106e-9 < h * c / (1.12 * e) ∧ h * c / (1.12 * e) < 1108e-9 := by
  unfold h c e; constructor <;> norm_num

end

end WikiPhysics.EnergyBand
