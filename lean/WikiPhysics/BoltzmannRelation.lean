import WikiPhysics.Basic

/-!
# Boltzmann relation in a plasma (יחס בולצמן)

**No experimental axiom for the relation itself**: in practice the
Boltzmann relation is used to *define* the electron temperature from Langmuir
probe data (the exponential part of the I–V curve), so comparing it with such
data would be circular.  The one measured input is `ε₀` (CODATA bar), used in
the Debye-length example.

Checks:
* `n(φ) = n₁ exp(e(φ − φ₁)/kT)` solves the force balance `kT dn/dφ = e n`,
  and it is path independent (`φ₁ → φ₂ → φ₃` equals `φ₁ → φ₃`);
* linearisation `exp x ≥ 1 + x`;
* the screened profile `f(r) = exp(−r/λ)` satisfies `f'' = f/λ²`, so
  `exp(−r/λ)/r` solves the linearised Poisson–Boltzmann equation for `r > 0`;
* the Debye length of the glow-discharge example
  (`n = 10¹⁶ m⁻³`, `kT = 2 eV`) is between 0.105 and 0.106 mm;
* floating potential: equating the Boltzmann electron flux with the Bohm ion
  flux gives `exp(eφ_f/kT)² = 2π m_e/m_i` (times `e`, from the presheath
  factor `e^{-1/2}`, which is kept separate here).
-/

namespace WikiPhysics.BoltzmannRelation

open WikiPhysics

/-- The Boltzmann profile satisfies `kT n' = e n` (here `q = e/kT`). -/
theorem force_balance (n1 q φ1 φ : ℝ) :
    HasDerivAt (fun x => n1 * Real.exp (q * (x - φ1))) (q * (n1 * Real.exp (q * (φ - φ1)))) φ := by
  have h1 : HasDerivAt (fun x => q * (x - φ1)) q φ := by
    simpa using ((hasDerivAt_id φ).sub_const φ1).const_mul q
  have h2 := (Real.hasDerivAt_exp (q * (φ - φ1))).comp φ h1
  have h3 := h2.const_mul n1
  convert h3 using 1; ring

/-- Path independence. -/
theorem path_independent (n1 q φ1 φ2 φ3 : ℝ) :
    (n1 * Real.exp (q * (φ2 - φ1))) * Real.exp (q * (φ3 - φ2)) = n1 * Real.exp (q * (φ3 - φ1)) := by
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Linearisation used for the Debye length. -/
theorem linearisation (x : ℝ) : 1 + x ≤ Real.exp x := by
  have := Real.add_one_le_exp x; linarith

/-- `f(r) = exp(−r/λ)` has `f' = −f/λ` ... -/
theorem screened_first (L r : ℝ) :
    HasDerivAt (fun x => Real.exp (-x / L)) (-(1 / L) * Real.exp (-r / L)) r := by
  have h1 : HasDerivAt (fun x : ℝ => -x / L) (-(1 / L)) r := by
    have := ((hasDerivAt_id r).neg).div_const L
    simpa [neg_div] using this
  have := (Real.hasDerivAt_exp (-r / L)).comp r h1
  convert this using 1; ring

/-- ... and `f'' = f/λ²`. -/
theorem screened_second (L r : ℝ) :
    HasDerivAt (fun x => -(1 / L) * Real.exp (-x / L)) ((1 / L ^ 2) * Real.exp (-r / L)) r := by
  have := (screened_first L r).const_mul (-(1 / L))
  convert this using 1; ring

def eps0_bar : Bar := pm 8.8541878188e-12 1.4e-21
axiom eps0 : ℝ
axiom eps0_in : eps0_bar.mem eps0

/-- Debye length, glow discharge: `√(ε₀ · 2 eV / (10¹⁶ · e)) ∈ (1.05, 1.06)·10⁻⁴ m`. -/
theorem debye_glow :
    (1.05e-4:ℝ) < Real.sqrt (eps0 * 2 / (1e16 * e)) ∧ Real.sqrt (eps0 * 2 / (1e16 * e)) < 1.06e-4 := by
  obtain ⟨a1, a2⟩ := eps0_in; simp only [eps0_bar, pm] at a1 a2
  have hpos : (0:ℝ) < 1e16 * e := by unfold e; norm_num
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hpos]; unfold e; nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hpos]; unfold e; nlinarith

/-- Floating potential: `(4 c_s / v̄_e)² = 2π m_e/m_i` with `c_s = √(T/m_i)`,
`v̄_e = √(8T/(π m_e))`. -/
theorem floating_ratio (T me mi : ℝ) (hT : 0 < T) (he : 0 < me) (hi : 0 < mi) :
    (4 * Real.sqrt (T / mi) / Real.sqrt (8 * T / (Real.pi * me))) ^ 2 = 2 * Real.pi * me / mi := by
  have hp := Real.pi_pos
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  ring

end WikiPhysics.BoltzmannRelation
