import WikiPhysics.Basic

/-!
# Strangeness (מוזרות)

Exact statements:
* `gmn_*`: `Q = I₃ + (B + S)/2` for the three light quarks, and `gmn_additive`: the relation survives addition, so it
  holds for every combination of quarks and antiquarks;
* `reactions`: strangeness bookkeeping of the reactions in the article;
* `threshold`: solving `s = M²` for the beam energy; `th_*`: the numbers 768 and 1360 MeV.

Experiment (axioms, Particle Data Group 2025, published errors):
* `tau_L`: mean life of Λ, (2.617 ± 0.010) × 10⁻¹⁰ s; `Gam`: width of Σ(1385)⁺, 36.2 ± 0.7 MeV;
* `strong_decay_outside_error_bar`: the strong time `ħ/Γ` is more than 10¹³ times shorter than the measured life of Λ:
  the "ordinary" lifetime is excluded.
* `m_L`: mass of Λ, 1115.683 ± 0.006 MeV; `no_kaon_channel`: Λ is lighter than nucleon + antikaon.
-/

namespace WikiPhysics.StrangenessNumber

noncomputable section

/-- charge, I₃, baryon number, strangeness -/
structure Q4 where
  q : ℚ
  i : ℚ
  b : ℚ
  s : ℚ

def GMN (x : Q4) : Prop := x.q = x.i + (x.b + x.s) / 2

def up : Q4 := ⟨2 / 3, 1 / 2, 1 / 3, 0⟩
def down : Q4 := ⟨-1 / 3, -1 / 2, 1 / 3, 0⟩
def strange : Q4 := ⟨-1 / 3, 0, 1 / 3, -1⟩
def add (x y : Q4) : Q4 := ⟨x.q + y.q, x.i + y.i, x.b + y.b, x.s + y.s⟩
def anti (x : Q4) : Q4 := ⟨-x.q, -x.i, -x.b, -x.s⟩

theorem gmn_quarks : GMN up ∧ GMN down ∧ GMN strange := by
  unfold GMN up down strange; norm_num

theorem gmn_additive (x y : Q4) (hx : GMN x) (hy : GMN y) : GMN (add x y) := by
  unfold GMN add at *; simp only; rw [hx, hy]; ring

theorem gmn_anti (x : Q4) (hx : GMN x) : GMN (anti x) := by
  unfold GMN anti at *; simp only; rw [hx]; ring

theorem reactions : (0 + 0 : ℤ) = -1 + 1 ∧ (-1 + 0 : ℤ) = -1 + 0 ∧ (0 + 0 : ℤ) ≠ -1 + 0 ∧ (-1 + 0 : ℤ) = -3 + 1 + 1 := by
  norm_num

theorem threshold (E m p M : ℝ) (hp : p ≠ 0) (h : m ^ 2 + p ^ 2 + 2 * p * E = M ^ 2) :
    E = (M ^ 2 - m ^ 2 - p ^ 2) / (2 * p) := by
  rw [← h]; field_simp; try ring

def Tth (M : ℝ) : ℝ := (M ^ 2 - 139.570 ^ 2 - 938.272 ^ 2) / (2 * 938.272) - 139.570

theorem th_LK : (767 : ℝ) < Tth (1115.683 + 497.611) ∧ Tth (1115.683 + 497.611) < (769 : ℝ) := by
  unfold Tth; norm_num

theorem th_KK : (1359 : ℝ) < Tth (2 * 493.677 + 939.565) ∧ Tth (2 * 493.677 + 939.565) < (1360 : ℝ) := by
  unfold Tth; norm_num

/-- Gell-Mann–Okubo relation with the averaged masses: the two sides differ by 0.5 to 0.6 % -/
theorem okubo : (0.005 : ℝ) < (3 * 1115.683 + 1193.15 - 2 * (938.92 + 1318.29)) / (3 * 1115.683 + 1193.15) ∧
    (3 * 1115.683 + 1193.15 - 2 * (938.92 + 1318.29)) / (3 * 1115.683 + 1193.15) < (0.006 : ℝ) := by norm_num

/-! ## Measurements -/

/-- in units of 10⁻¹⁰ s -/
axiom tau_L : ℝ
axiom tau_L_bar : (pm 2.617 0.010).mem tau_L
/-- MeV -/
axiom Gam : ℝ
axiom Gam_bar : (pm 36.2 0.7).mem Gam
axiom m_L : ℝ
axiom m_L_bar : (pm 1115.683 0.006).mem m_L

/-- `ħ = 6.582e-22 MeV s = 6.582e-12` in units of 10⁻¹⁰ s · MeV -/
theorem strong_decay_outside_error_bar : 1e13 * (6.582e-12 / Gam) < tau_L := by
  have a : (36.2 - 0.7 : ℝ) ≤ Gam := Gam_bar.1
  have b : (2.617 - 0.010 : ℝ) ≤ tau_L := tau_L_bar.1
  have hG : (0 : ℝ) < Gam := by linarith [show (0 : ℝ) < 36.2 - 0.7 by norm_num]
  have h : 1e13 * (6.582e-12 / Gam) = 65.82 / Gam := by
    rw [← mul_div_assoc]; norm_num
  rw [h, div_lt_iff₀ hG]
  have : (2.607 : ℝ) * 35.5 ≤ tau_L * Gam := by
    apply mul_le_mul <;> linarith
  linarith [show (65.82 : ℝ) < 2.607 * 35.5 by norm_num]

theorem no_kaon_channel : m_L < 938.272 + 493.677 := by
  have : m_L ≤ (1115.683 + 0.006 : ℝ) := m_L_bar.2
  linarith [show (1115.683 + 0.006 : ℝ) < 938.272 + 493.677 by norm_num]

end

end WikiPhysics.StrangenessNumber
