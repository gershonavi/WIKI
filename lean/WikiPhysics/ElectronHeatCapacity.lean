import WikiPhysics.Basic

/-!
# Heat capacity of the electron gas (קיבול החום של גז האלקטרונים)

* **Experimental axiom.** Sommerfeld coefficient of copper, `γ = 0.695 ± 0.010 mJ/(mol K²)`.
  The value is the textbook (Kittel) figure, recalled from memory; the bar is **ours**, not a
  published uncertainty.
* **Theory (exact algebra).**
  * Free-electron density of states `g = A√ε`: derivative `A/(2√ε)` (`dos_deriv`) and
    `g'/g = 1/(2ε)` (`free_dos_logderiv`); `g(E_F) = 3N/(2E_F)` from `N = (2/3) A E_F √E_F`
    (`dos_at_EF`).
  * Chemical potential: `E_F - (π²/6)(k_BT)²/(2E_F) = E_F[1 - (π²/12)(k_BT/E_F)²]` (`mu_shift`).
  * Energy: the shift of `μ` cancels the `E_F g'` term exactly, leaving `(π²/6)(k_BT)² g`
    (`energy_cancellation`); `γ = (π²/3) g k_B² = (π²/2) R/T_F` per mole (`gamma_free_identity`).
  * Sommerfeld integral: the first four terms of `η(2)` sum to `115/144`, and
    `π²/12 ∈ (0.8224, 0.8225)`. The value `∫ x²eˣ/(eˣ+1)² = π²/3` itself is **used, not proved**.
* **Copper (E_F = 7.00 eV, input).** `T_F = 7 e/k_B ∈ (81231, 81232)` K; free-electron
  `γ ∈ (5.050, 5.052) × 10⁻⁴ J/(mol K²)`; `free_electron_excluded` proves it lies below the
  measured bar, and `thermal_mass_bounds` gives `m*/m = γ_meas/γ_free ∈ (1.35, 1.40)` (a
  definition of `m*`, not an independent prediction). `β = (12π⁴/5) R/343³ ∈ (4.816, 4.818) × 10⁻⁵`;
  the crossover `γT = βT³` happens at `T ∈ (3.77, 3.83)` K; at 300 K `γT/3R < 0.0085` and the
  Drude value `3R/2` exceeds `γT` by a factor above 58; the shift `(π²/12)(300/T_F)² ∈
  (1.12, 1.13) × 10⁻⁵`.
* **Not checked.** The Sommerfeld expansion as an asymptotic statement, the table of other
  metals, heavy fermions and the BCS jump.
-/

namespace WikiPhysics.ElectronHeatCapacity
open WikiPhysics

noncomputable section

/-! ## Free-electron density of states -/

theorem dos_deriv (A E : ℝ) (hE : 0 < E) :
    HasDerivAt (fun x => A * Real.sqrt x) (A * (1 / (2 * Real.sqrt E))) E :=
  (Real.hasDerivAt_sqrt hE.ne').const_mul A

theorem free_dos_logderiv (A E : ℝ) (hA : A ≠ 0) (hE : 0 < E) :
    (A * (1 / (2 * Real.sqrt E))) / (A * Real.sqrt E) = 1 / (2 * E) := by
  have hs : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  have e1 : ∀ s : ℝ, s ≠ 0 → (A * (1 / (2 * s))) / (A * s) = 1 / (2 * s ^ 2) := by
    intro s hs'
    first | (field_simp; ring) | field_simp
  rw [e1 _ hs, Real.sq_sqrt hE.le]

theorem dos_at_EF (A E s : ℝ) (hE : E ≠ 0) : 3 * (2 / 3 * A * E * s) / (2 * E) = A * s := by
  first | (field_simp; ring) | field_simp

/-! ## Chemical potential and energy -/

theorem mu_shift (E t : ℝ) (hE : E ≠ 0) :
    E - Real.pi ^ 2 / 6 * t ^ 2 * (1 / (2 * E)) = E * (1 - Real.pi ^ 2 / 12 * (t / E) ^ 2) := by
  first | (field_simp; ring) | field_simp

theorem energy_cancellation (E g g' t : ℝ) (hg : g ≠ 0) :
    E * g * (-(Real.pi ^ 2 / 6) * t ^ 2 * g' / g) + Real.pi ^ 2 / 6 * t ^ 2 * (g + E * g') =
      Real.pi ^ 2 / 6 * t ^ 2 * g := by
  first | (field_simp; ring) | field_simp

theorem gamma_free_identity (NA' kb EF : ℝ) (hE : EF ≠ 0) (hk : kb ≠ 0) :
    Real.pi ^ 2 / 3 * (3 * NA' / (2 * EF)) * kb ^ 2 = Real.pi ^ 2 / 2 * (NA' * kb) / (EF / kb) := by
  first | (field_simp; ring) | field_simp

/-! ## The Sommerfeld constant -/

theorem eta_four_terms : (1 : ℝ) - 1 / 4 + 1 / 9 - 1 / 16 = 115 / 144 := by norm_num

theorem pi_sq_bounds : (9.8696 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < 9.869607 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have q1 : (3.141592 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) p1.le 2
  have q2 : Real.pi ^ 2 ≤ (3.141593 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le p2.le 2
  constructor
  · have : (9.8696 : ℝ) < 3.141592 ^ 2 := by norm_num
    linarith
  · have : (3.141593 : ℝ) ^ 2 < 9.869607 := by norm_num
    linarith

theorem eta2_bounds : (0.8224 : ℝ) < Real.pi ^ 2 / 12 ∧ Real.pi ^ 2 / 12 < 0.8225 := by
  obtain ⟨a, b⟩ := pi_sq_bounds
  constructor <;> linarith

/-! ## Copper -/

/-- Fermi temperature of copper, `E_F = 7.00 eV`. -/
def TF : ℝ := 7 * e / kB

theorem TF_bounds : (81231 : ℝ) < TF ∧ TF < 81232 := by
  unfold TF e kB
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- Free-electron Sommerfeld coefficient, J/(mol K²). -/
def gamma_free : ℝ := Real.pi ^ 2 / 2 * R / TF

def c0 : ℝ := R * kB / (14 * e)

theorem gamma_free_eq : gamma_free = Real.pi ^ 2 * c0 := by
  unfold gamma_free c0 TF
  have he : e ≠ 0 := by unfold e; norm_num
  have hk : kB ≠ 0 := by unfold kB; norm_num
  first | (field_simp; ring) | field_simp

theorem c0_bounds : (5.11774e-5 : ℝ) < c0 ∧ c0 < 5.11776e-5 := by
  unfold c0 R kB NA e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem gamma_free_bounds : (5.050e-4 : ℝ) < gamma_free ∧ gamma_free < 5.052e-4 := by
  rw [gamma_free_eq]
  obtain ⟨a, b⟩ := pi_sq_bounds
  obtain ⟨c1, c2⟩ := c0_bounds
  constructor
  · have := mul_lt_mul'' a c1 (by norm_num) (by norm_num)
    linarith
  · have := mul_lt_mul'' b c2 (by positivity) (by linarith)
    linarith

/-- Measured Sommerfeld coefficient of copper, J/(mol K²). -/
axiom gamma_Cu : ℝ
/-- 0.695 mJ/(mol K²) with **our** bar ±0.010 mJ/(mol K²). -/
axiom gamma_Cu_bar : (pm 0.695e-3 0.010e-3).mem gamma_Cu

theorem free_electron_excluded : gamma_free < gamma_Cu := by
  obtain ⟨a, b⟩ := gamma_free_bounds
  obtain ⟨m1, m2⟩ := gamma_Cu_bar
  simp only [pm] at m1
  linarith

theorem thermal_mass_bounds : (1.35 : ℝ) < gamma_Cu / gamma_free ∧ gamma_Cu / gamma_free < 1.40 := by
  obtain ⟨a, b⟩ := gamma_free_bounds
  obtain ⟨m1, m2⟩ := gamma_Cu_bar
  simp only [pm] at m1 m2
  have hp : 0 < gamma_free := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-! ## Lattice term and crossover -/

theorem R_bounds : (8.314462 : ℝ) < R ∧ R < 8.314463 := by
  unfold R kB NA; constructor <;> norm_num

def beta : ℝ := 12 * Real.pi ^ 4 / 5 * R / 343 ^ 3

theorem beta_bounds : (4.816e-5 : ℝ) < beta ∧ beta < 4.818e-5 := by
  obtain ⟨r1, r2⟩ := R_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have q1 : (3.141592 : ℝ) ^ 4 ≤ Real.pi ^ 4 := pow_le_pow_left₀ (by norm_num) p1.le 4
  have q2 : Real.pi ^ 4 ≤ (3.141593 : ℝ) ^ 4 := pow_le_pow_left₀ Real.pi_pos.le p2.le 4
  have e1 : (97.4090 : ℝ) < 3.141592 ^ 4 := by norm_num
  have e2 : (3.141593 : ℝ) ^ 4 < 97.40914 := by norm_num
  have hR : 0 < R := by linarith
  have lo := mul_lt_mul'' (show (97.4090 : ℝ) < Real.pi ^ 4 by linarith) r1 (by norm_num) (by norm_num)
  have hi := mul_lt_mul'' (show Real.pi ^ 4 < (97.40914 : ℝ) by linarith) r2 (by positivity) hR.le
  unfold beta
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem crossover (T : ℝ) (hT : 0 < T) (h : gamma_Cu * T = beta * T ^ 3) : 3.77 < T ∧ T < 3.83 := by
  obtain ⟨b1, b2⟩ := beta_bounds
  obtain ⟨m1, m2⟩ := gamma_Cu_bar
  simp only [pm] at m1 m2
  have hg : gamma_Cu = beta * T ^ 2 := by
    apply mul_right_cancel₀ hT.ne'
    rw [h]; ring
  constructor
  · by_contra hc
    push_neg at hc
    have t2 : T ^ 2 ≤ (3.77 : ℝ) ^ 2 := pow_le_pow_left₀ hT.le hc 2
    have t3 : beta * T ^ 2 ≤ beta * 3.77 ^ 2 := mul_le_mul_of_nonneg_left t2 (by linarith)
    nlinarith
  · by_contra hc
    push_neg at hc
    have t2 : (3.83 : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    have t3 : beta * 3.83 ^ 2 ≤ beta * T ^ 2 := mul_le_mul_of_nonneg_left t2 (by linarith)
    nlinarith

theorem room_temperature_fraction : gamma_Cu * 300 / (3 * R) < 0.0085 := by
  obtain ⟨r1, r2⟩ := R_bounds
  obtain ⟨m1, m2⟩ := gamma_Cu_bar
  simp only [pm] at m1 m2
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

theorem drude_factor : 58 * (gamma_Cu * 300) < 3 / 2 * R := by
  obtain ⟨r1, r2⟩ := R_bounds
  obtain ⟨m1, m2⟩ := gamma_Cu_bar
  simp only [pm] at m1 m2
  nlinarith

theorem mu_shift_Cu_300 :
    (1.12e-5 : ℝ) < Real.pi ^ 2 / 12 * (300 / TF) ^ 2 ∧ Real.pi ^ 2 / 12 * (300 / TF) ^ 2 < 1.13e-5 := by
  obtain ⟨a, b⟩ := eta2_bounds
  obtain ⟨t1, t2⟩ := TF_bounds
  have hT : 0 < TF := by linarith
  have s1 : (300 / 81232 : ℝ) < 300 / TF := by
    rw [div_lt_div_iff₀ (by norm_num) hT]; nlinarith
  have s2 : 300 / TF < (300 / 81231 : ℝ) := by
    rw [div_lt_div_iff₀ hT (by norm_num)]; nlinarith
  have hs0 : (0 : ℝ) < 300 / 81232 := by norm_num
  have sq1 : (300 / 81232 : ℝ) ^ 2 < (300 / TF) ^ 2 := by
    have := mul_lt_mul'' s1 s1 hs0.le hs0.le
    nlinarith
  have sq2 : (300 / TF) ^ 2 < (300 / 81231 : ℝ) ^ 2 := by
    have h0 : 0 ≤ 300 / TF := by positivity
    have := mul_lt_mul'' s2 s2 h0 h0
    nlinarith
  have e1 : (1.3639e-5 : ℝ) < (300 / 81232) ^ 2 := by norm_num
  have e2 : (300 / 81231 : ℝ) ^ 2 < 1.36395e-5 := by norm_num
  constructor
  · have := mul_lt_mul'' a (show (1.3639e-5 : ℝ) < (300 / TF) ^ 2 by linarith) (by norm_num) (by norm_num)
    linarith
  · have := mul_lt_mul'' b (show (300 / TF) ^ 2 < (1.36395e-5 : ℝ) by linarith) (by positivity) (by positivity)
    linarith

end

end WikiPhysics.ElectronHeatCapacity
