import WikiPhysics.Basic

/-!
# Charge ordering (סידור מטען)

**No experimental axiom.** The transition temperatures in the article (Verwey transition of
magnetite near 123 K, organic salts) are quoted data that the models discussed do not predict;
the numerical example is an exact diagonalization of a model. Exact checks:
* atomic limit (`t = 0`) of spinless fermions with nearest-neighbour repulsion `V` on a 4-site
  ring at half filling: the six configurations with two particles have Coulomb energies
  `V Σ nᵢnᵢ₊₁` equal to 0 for the two alternating (charge-ordered) ones and `V` for the four others,
  so for `V > 0` charge order is the ground state;
* the Jordan–Wigner mapping to the XXZ chain gives anisotropy `Δ = V/(2t)`; the isotropic point
  `Δ = 1` is `V = 2t`;
* magnetite: two `Fe^{2.5+}` B-site ions disproportionate into `Fe²⁺ + Fe³⁺` (charge conserved),
  and the formula unit `Fe²⁺Fe³⁺₂O₄` is neutral: `2 + 2·3 − 4·2 = 0`.
-/

namespace WikiPhysics.ChargeOrdering

/-- Coulomb energy (in units of V) of a configuration on a 4-site ring. -/
def energy (c : Fin 4 → ℕ) : ℕ := c 0 * c 1 + c 1 * c 2 + c 2 * c 3 + c 3 * c 0

def cfg (a b c d : ℕ) : Fin 4 → ℕ := ![a, b, c, d]

theorem alternating : energy (cfg 1 0 1 0) = 0 ∧ energy (cfg 0 1 0 1) = 0 := by decide

theorem adjacent : energy (cfg 1 1 0 0) = 1 ∧ energy (cfg 0 1 1 0) = 1 ∧
    energy (cfg 0 0 1 1) = 1 ∧ energy (cfg 1 0 0 1) = 1 := by decide

theorem xxz_isotropic (V t : ℝ) (ht : 0 < t) : V / (2 * t) = 1 ↔ V = 2 * t := by
  rw [div_eq_one_iff_eq (by positivity)]

theorem disproportionation : (2.5 : ℚ) + 2.5 = 2 + 3 := by norm_num

theorem magnetite_neutral : (2 : ℤ) + 2 * 3 - 4 * 2 = 0 := by norm_num

end WikiPhysics.ChargeOrdering
