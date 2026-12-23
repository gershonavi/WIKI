import WikiPhysics.Basic

/-!
# Acceptors in silicon — mass-action law with a measured intrinsic carrier density

* Experimental axiom: intrinsic carrier density of silicon at 300 K, Sproul, Green & Zhao,
  Appl. Phys. Lett. 57, 255 (1990): nᵢ = (1.01 ± 0.03)·10¹⁰ cm⁻³ (one standard deviation).
* Within: in silicon doped with N_A = 10¹⁶ cm⁻³ boron acceptors (all ionised, p = N_A), the
  minority electron density n = nᵢ²/N_A lies in [9 604, 10 816] cm⁻³ for every nᵢ in the bar.
  This propagates the bar through the mass-action law np = nᵢ².
* Excluded: the old textbook value nᵢ = 1.45·10¹⁰ cm⁻³ and nᵢ = 1.5·10¹⁰ cm⁻³.
* Honest note: Altermatt et al. (2003) reinterpreted the same experiment with band-gap narrowing
  and obtained 9.65·10⁹ cm⁻³, which lies just below this bar (about 1.5 σ); recorded as a theorem.
* Calculations: resistivity 1/(q·p·μ_p) with μ_p = 450 cm²/(V·s) is about 1.387 Ω·cm; the
  hydrogenic acceptor estimate 13.606 eV·m*/ε_r² with m* = 0.49 and ε_r = 11.7 is about 48.7 meV.
-/

namespace WikiPhysics.AcceptorSemiconductor

axiom nIntrinsic : ℝ
axiom sproulGreenZhao : (pm 1.01e10 0.03e10).mem nIntrinsic

theorem minority_within_error_bar (n : ℝ) (hn : (pm 1.01e10 0.03e10).mem n) :
    9604 ≤ n ^ 2 / 1e16 ∧ n ^ 2 / 1e16 ≤ 10816 := by
  unfold pm Bar.mem at hn; obtain ⟨h1, h2⟩ := hn
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem textbook_145_excluded : ¬ (pm 1.01e10 0.03e10).mem (1.45e10 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem value_15_excluded : ¬ (pm 1.01e10 0.03e10).mem (1.5e10 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem altermatt_just_outside : ¬ (pm 1.01e10 0.03e10).mem (9.65e9 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem resistivity : (1.386 : ℝ) ≤ 1 / (1.602176634e-19 * 1e16 * 450) ∧
    1 / (1.602176634e-19 * 1e16 * 450) ≤ (1.388 : ℝ) := by
  constructor
  · rw [le_div_iff₀ (by norm_num)]; norm_num
  · rw [div_le_iff₀ (by norm_num)]; norm_num

theorem hydrogenic_estimate : (0.0487 : ℝ) ≤ 13.606 * 0.49 / 11.7 ^ 2 ∧
    13.606 * 0.49 / 11.7 ^ 2 ≤ (0.0488 : ℝ) := by
  constructor
  · rw [le_div_iff₀ (by norm_num)]; norm_num
  · rw [div_le_iff₀ (by norm_num)]; norm_num

end WikiPhysics.AcceptorSemiconductor
