import WikiPhysics.Basic

/-!
# Nuclear structure (מבנה הגרעין)

* Liquid-drop formula with a_V = 15.8, a_S = 18.3, a_C = 0.714, a_A = 23.2, a_P = 12 MeV applied to
  ⁵⁶Fe (A = 56, Z = 26): B ≈ 490.6 MeV. Measured (AME 2020): 492.254 MeV. The formula is within 1 %;
  the "volume term only" picture (884.8 MeV) is excluded.
* Shell model: oscillator shells hold (N+1)(N+2) nucleons, cumulative (N+1)(N+2)(N+3)/3 = 2, 8, 20, 40, 70,
  112; spin–orbit coupling pulls the j = N + ½ level (2N + 2 states) down into the shell below, giving
  2, 8, 20, 20+8 = 28, 40+10 = 50, 70+12 = 82, 112+14 = 126.
* Size: a uniform sphere of radius R = 1.2 A^{1/3} fm has rms radius √(3/5) R; for ²⁰⁸Pb this is 5.507 fm,
  vs. the measured charge rms radius 5.5012(13) fm — agreement to 0.2 %.
-/

namespace WikiPhysics.NuclearStructure

theorem cbrt56 (c : ℝ) (hc : 0 < c) (h : c ^ 3 = 56) : 3.8258 < c ∧ c < 3.826 := by
  constructor
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ hc.le hn 3
    rw [h] at this; norm_num at this
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ (by norm_num) hn 3
    rw [h] at this; norm_num at this

theorem sqrt56 : 7.4833 < Real.sqrt 56 ∧ Real.sqrt 56 < 7.4834 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

noncomputable def semf (c s : ℝ) : ℝ := 15.8 * 56 - 18.3 * c ^ 2 - 0.714 * 26 * 25 / c - 23.2 * 16 / 56 + 12 / s

theorem semf_fe56 (c s : ℝ) (hc1 : 3.8258 < c) (hc2 : c < 3.826) (hs1 : 7.4833 < s) (hs2 : s < 7.4834) :
    490.5 < semf c s ∧ semf c s < 490.7 := by
  have hc0 : 0 < c := by linarith
  have hs0 : 0 < s := by linarith
  have q1 : 121.29 < 0.714 * 26 * 25 / c := by rw [lt_div_iff₀ hc0]; nlinarith
  have q2 : 0.714 * 26 * 25 / c < 121.31 := by rw [div_lt_iff₀ hc0]; nlinarith
  have p1 : 1.6035 < 12 / s := by rw [lt_div_iff₀ hs0]; nlinarith
  have p2 : 12 / s < 1.6036 := by rw [div_lt_iff₀ hs0]; nlinarith
  have c1 : 14.636 < c ^ 2 := by nlinarith
  have c2 : c ^ 2 < 14.639 := by nlinarith
  unfold semf; constructor <;> nlinarith

axiom B_fe56 : ℝ
axiom B_fe56_bar : (pm 492.254 0.001).mem B_fe56

theorem semf_within_one_percent (c s B : ℝ) (hc1 : 3.8258 < c) (hc2 : c < 3.826) (hs1 : 7.4833 < s)
    (hs2 : s < 7.4834) (hB : (pm 492.254 0.001).mem B) : |semf c s - B| < 0.01 * B := by
  obtain ⟨h1, h2⟩ := semf_fe56 c s hc1 hc2 hs1 hs2
  obtain ⟨b1, b2⟩ := hB
  norm_num at b1 b2
  rw [abs_lt]; constructor <;> linarith

theorem volume_only_excluded (B : ℝ) (hB : (pm 492.254 0.001).mem B) : ¬ (|15.8 * 56 - B| < 0.01 * B) := by
  obtain ⟨b1, b2⟩ := hB
  norm_num at b1 b2
  rw [abs_lt]; rintro ⟨_, h⟩; linarith

/-! ## Magic numbers -/

theorem oscillator_shells : (List.range 7).map (fun N => (N + 1) * (N + 2) * (N + 3) / 3) = [2, 8, 20, 40, 70, 112, 168] := by
  decide

theorem spin_orbit_magic :
    [2, 8, 20, 20 + 2 * 3 + 2, 40 + 2 * 4 + 2, 70 + 2 * 5 + 2, 112 + 2 * 6 + 2] = [2, 8, 20, 28, 50, 82, 126] := by
  decide

/-! ## Radius of lead-208 -/

theorem cbrt208 (c : ℝ) (hc : 0 < c) (h : c ^ 3 = 208) : 5.9249 < c ∧ c < 5.9251 := by
  constructor
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ hc.le hn 3
    rw [h] at this; norm_num at this
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ (by norm_num) hn 3
    rw [h] at this; norm_num at this

theorem pb208_rms (c q : ℝ) (hc1 : 5.9249 < c) (hc2 : c < 5.9251) (hq : q ^ 2 = 3 / 5) (hq0 : 0 < q) :
    |q * 1.2 * c - 5.5012| < 0.002 * 5.5012 := by
  have q1 : 0.7745 < q := by nlinarith
  have q2 : q < 0.7746 := by nlinarith
  rw [abs_lt]; constructor <;> nlinarith

end WikiPhysics.NuclearStructure
