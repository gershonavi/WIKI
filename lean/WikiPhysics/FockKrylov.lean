import WikiPhysics.Basic

/-!
# Fock–Krylov theorem (משפט פוק–קרילוב)

**No experimental axiom**: a theorem; the experiments quoted (Itano et al. 1990,
Wilkinson et al. 1997, Fischer et al. 2001, Rothe et al. 2006) are qualitative
confirmations of its consequences here.

Checks:
* `lorentz_inverse`: in real-pair arithmetic, `(a − ix)(a + ix) = a² + x²`
  (real part `a·a − (−x)·x`, imaginary part `a·x + (−x)·a = 0`), so
  `1/(a − ix) = (a + ix)/(a² + x²)` and its real part is `a/(a² + x²)`; with
  `a = Γ/2` this is the Breit–Wigner shape `(Γ/2)/(x² + Γ²/4)`;
* `exp_decay_modulus`: `cos² + sin² = 1` (the phase `e^{−iE₀t}` has modulus 1) and
  `(e^{−Γt/2})² = e^{−Γt}`;
* `short_time`: `(1 − b)² + a² = 1 − 2b + a² + b²` (the `t²` coefficient of `|A|²` is
  `⟨E⟩² − ⟨E²⟩ = −(ΔE)²`);
* `zeno_bernoulli`: `1 − 1/N ≤ (1 − 1/N²)^N` for `N ≥ 1`; numerically `≥ 0.9` and
  `≥ 0.99` for N = 10, 100;
* `hydrogen_2p_width`: `6.582119569e-16 / 1.596e-9` lies between 4.12e-7 and 4.13e-7 eV.
-/

namespace WikiPhysics.FockKrylov

open WikiPhysics

theorem lorentz_inverse (a x : ℝ) :
    a * a - (-x) * x = a ^ 2 + x ^ 2 ∧ a * x + (-x) * a = 0 := by
  constructor <;> ring

theorem breit_wigner_shape (Γ x : ℝ) :
    (Γ / 2) / ((Γ / 2) ^ 2 + x ^ 2) = (Γ / 2) / (x ^ 2 + Γ ^ 2 / 4) := by
  ring_nf

theorem exp_decay_modulus (E0 Γ t : ℝ) :
    Real.cos (E0 * t) ^ 2 + Real.sin (E0 * t) ^ 2 = 1 ∧
    Real.exp (-(Γ * t) / 2) ^ 2 = Real.exp (-(Γ * t)) := by
  constructor
  · rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  · rw [← Real.exp_nat_mul]; ring_nf

theorem short_time (a b : ℝ) : (1 - b) ^ 2 + a ^ 2 = 1 - 2 * b + a ^ 2 + b ^ 2 := by ring

theorem zeno_bernoulli (N : ℕ) (hN : 1 ≤ N) :
    1 - 1 / (N : ℝ) ≤ (1 - 1 / (N : ℝ) ^ 2) ^ N := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0:ℝ) < N := by linarith
  have hx : (-2:ℝ) ≤ -(1 / (N : ℝ) ^ 2) := by
    have : 1 / (N : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hb := one_add_mul_le_pow hx N
  have e : (N : ℝ) * (-(1 / (N : ℝ) ^ 2)) = -(1 / (N : ℝ)) := by
    field_simp
  rw [e] at hb
  have e2 : (1 + -(1 / (N : ℝ) ^ 2)) = 1 - 1 / (N : ℝ) ^ 2 := by ring
  rw [e2] at hb
  linarith

theorem zeno_numbers : (1:ℝ) - 1 / 10 = 0.9 ∧ (1:ℝ) - 1 / 100 = 0.99 := by norm_num

theorem hydrogen_2p_width :
    4.12e-7 < (6.582119569e-16:ℝ) / 1.596e-9 ∧ (6.582119569e-16:ℝ) / 1.596e-9 < 4.13e-7 := by
  constructor <;> norm_num

end WikiPhysics.FockKrylov
