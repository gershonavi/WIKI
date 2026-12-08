import WikiPhysics.Basic

/-!
# Friedrich Wagner — H-mode confinement against the IPB98(y,2) scaling

* Experimental axiom (database scatter, flagged): ITER-like H-mode discharges in the multi-machine database,
  confinement enhancement H₉₈ = 0.91 with RMS scatter 28 % (±0.255) (Sips et al., Nucl. Fusion 58, 126010 (2018)).
* Theory: the IPB98(y,2) H-mode scaling itself, H = 1 — inside. (The theory is an empirical regression; the
  article says so.)
* Excluded: L-mode confinement (H₉₈ ≈ 0.45).
* Worked numbers: ITER's IPB98 energy confinement time and stored energy, the H-mode factor of two.
-/

namespace WikiPhysics.FriedrichWagner

axiom H98 : ℝ
axiom H98_measured : (pm 0.91 0.255).mem H98

theorem ipb98_within_error_bar : (pm 0.91 0.255).mem 1 := by constructor <;> norm_num

theorem l_mode_excluded : ¬ (pm 0.91 0.255).mem 0.45 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem scatter : (0.91 : ℝ) * 0.28 = 0.2548 := by norm_num

/-- W = P τ_E: 87 MW × 3.67 s ≈ 319 MJ. -/
theorem iter_energy : (87 : ℝ) * 3.67 = 319.29 := by norm_num

end WikiPhysics.FriedrichWagner
