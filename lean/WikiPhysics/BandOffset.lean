import WikiPhysics.Basic

/-!
# Band offset — how the gap difference of GaAs/AlGaAs splits

For GaAs / Al_xGa₁₋ₓAs (x < 0.45) the direct gap difference is ΔE_g = 1.247 x eV, and the
fraction that goes to the conduction band is Q_c = ΔE_c/ΔE_g.

* Experimental axiom: Q_c ≈ 0.65 from quantum-well spectroscopy and C–V/I–V measurements after
  the 1984 revision; reported values range over roughly 0.60–0.68, so the bar ± 0.03 is *ours*.
* `dingle_excluded`: the original "85 : 15" split (Dingle 1974, Q_c = 0.85) is excluded.
* `anderson_excluded`: Anderson's rule with χ(AlGaAs) = χ(GaAs) − 1.1 x gives
  Q_c = 1.1/1.247 ≈ 0.88, excluded.
* `common_anion_excluded`: the common-anion rule (ΔE_v = 0, Q_c = 1) is excluded.
* `offsets_x03`: for x = 0.3 and Q_c in the bar, 0.232 eV < ΔE_c < 0.255 eV and
  0.119 eV < ΔE_v < 0.143 eV.
No theory in this file derives 0.65; all checks against the bar are exclusions.
-/

namespace WikiPhysics.BandOffset

def dEg (x : ℝ) : ℝ := 1.247 * x

def barQ : Bar := ⟨0.65 - 0.03, 0.65 + 0.03⟩
axiom Qc : ℝ
axiom Qc_measured : barQ.mem Qc

theorem dingle_excluded : ¬ barQ.mem 0.85 := by
  rintro ⟨-, h⟩; norm_num [barQ] at h

theorem anderson_excluded : ¬ barQ.mem (1.1 / 1.247) := by
  rintro ⟨-, h⟩; norm_num [barQ] at h

theorem common_anion_excluded : ¬ barQ.mem 1 := by
  rintro ⟨-, h⟩; norm_num [barQ] at h

theorem offsets_x03 (q : ℝ) (hq : barQ.mem q) :
    0.231 < q * dEg 0.3 ∧ q * dEg 0.3 < 0.255 ∧
    0.119 < (1 - q) * dEg 0.3 ∧ (1 - q) * dEg 0.3 < 0.143 := by
  obtain ⟨h1, h2⟩ := hq
  norm_num [barQ] at h1 h2
  unfold dEg
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end WikiPhysics.BandOffset
