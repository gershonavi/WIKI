import WikiPhysics.Basic

/-!
# The Alpher–Bethe–Gamow paper — primordial helium

* Experimental axiom: primordial helium mass fraction from H II regions,
  Aver et al., JCAP 03 (2021) 027: Y_p = 0.2453 ± 0.0034.
* Within: the standard BBN network with the Planck baryon density predicts Y_p ≈ 0.2470,
  inside the bar.
* Excluded (honest record): the one-line estimate "n/p = 1/7 at nucleosynthesis", which gives
  Y = 2(n/p)/(1 + n/p) = 0.25, lies just outside the bar; a universe with no Big Bang helium
  (Y = 0) is excluded.
* Theory (algebra): if every neutron ends up in ⁴He, the helium mass fraction is
  Y = 4·(n/2)/(n + p) = 2x/(1 + x) with x = n/p.
* Arithmetic: Alpher and Herman's 1948 estimate of the present radiation temperature, about 5 K,
  versus the measured 2.7255 K: the ratio is about 1.8.
-/

namespace WikiPhysics.AlpherBetheGamow

def averYp : Bar := ⟨0.2453 - 0.0034, 0.2453 + 0.0034⟩

axiom primordialHelium : ℝ
axiom helium_measured : averYp.mem primordialHelium

theorem helium_fraction (n p : ℝ) (hp : 0 < p) (hn : 0 ≤ n) :
    4 * (n / 2) / (n + p) = 2 * (n / p) / (1 + n / p) := by
  have : n + p ≠ 0 := by linarith
  field_simp
  ring

theorem bbn_network_within_error_bar : averYp.mem 0.2470 := by
  show (0.2453 - 0.0034 : ℝ) ≤ 0.2470 ∧ (0.2470 : ℝ) ≤ 0.2453 + 0.0034
  constructor <;> norm_num

theorem one_seventh_estimate : 2 * ((1 : ℝ) / 7) / (1 + 1 / 7) = 1 / 4 := by norm_num

theorem one_seventh_excluded : ¬ averYp.mem (2 * ((1 : ℝ) / 7) / (1 + 1 / 7)) := by
  rw [one_seventh_estimate]
  rintro ⟨_, h⟩
  have h' : (1 / 4 : ℝ) ≤ 0.2453 + 0.0034 := h
  norm_num at h'

theorem no_helium_excluded : ¬ averYp.mem 0 := by
  rintro ⟨h, _⟩
  have h' : (0.2453 - 0.0034 : ℝ) ≤ 0 := h
  norm_num at h'

theorem cmb_ratio : (1.83 : ℝ) ≤ 5 / 2.7255 ∧ (5 / 2.7255 : ℝ) ≤ 1.84 := by
  constructor <;> norm_num

end WikiPhysics.AlpherBetheGamow
