import WikiPhysics.Basic

/-!
# Saint-Gobain — silvered mirrors, telescope blanks, growth rates and float lines

* Experimental axiom: the standard atomic weight of silver, Ar(Ag) = 107.8682 ± 0.0002
  (CIAAW/IUPAC); silver replaced the tin–mercury amalgam as the reflecting layer of mirrors.
* Within (honest note: a consistency check of the IUPAC isotopic abundances and AME masses,
  not an independent measurement): 0.51839·m(¹⁰⁷Ag) + 0.48161·m(¹⁰⁹Ag).
* Excluded: pure ¹⁰⁷Ag (106.9051), pure ¹⁰⁹Ag (108.9048) and the round value 108.
* Calculations: Fresnel reflectance ((n−1)/(n+1))² of a bare glass surface (4.3 % for n = 1.52);
  compound growth 1.1¹⁹ ≈ 6.1 and the 14.4 %/year growth of glass output (3.5 → 45 million m²,
  1950–1969); mass of the 100-inch Hooker blank (≈ 4.2 t); light-gathering ratio of the
  100-inch and 60-inch blanks; thermal expansion of a 2.54 m plate-glass disc per kelvin;
  area and ribbon speed of a 950 t/day float line.
-/

namespace WikiPhysics.SaintGobain

axiom arAg : ℝ
axiom ciaaw_silver : (pm 107.8682 0.0002).mem arAg

def isotopicMean : ℝ := 0.51839 * 106.9050915 + 0.48161 * 108.9047558

theorem isotopic_mean_within_error_bar : (pm 107.8682 0.0002).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one : (0.51839 : ℝ) + 0.48161 = 1 := by norm_num

theorem pure_ag107_excluded : ¬ (pm 107.8682 0.0002).mem (106.9050915 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem pure_ag109_excluded : ¬ (pm 107.8682 0.0002).mem (108.9047558 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem round_108_excluded : ¬ (pm 107.8682 0.0002).mem (108 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- A bare soda-lime glass surface (n = 1.52) reflects between 4.2 % and 4.3 %. -/
theorem fresnel_glass :
    (0.042 : ℝ) < ((1.52 - 1) / (1.52 + 1)) ^ 2 ∧ ((1.52 - 1) / (1.52 + 1) : ℝ) ^ 2 < 0.043 := by
  constructor <;> norm_num

/-- Sales growing 10 % a year for 19 years (1950–1969) multiply by about 6.1. -/
theorem sales_growth : (6.1 : ℝ) < 1.1 ^ 19 ∧ (1.1 : ℝ) ^ 19 < 6.2 := by
  constructor <;> norm_num

/-- Glass output 3.5 → 45 million m² in 19 years is 14.38–14.39 % a year. -/
theorem glass_output_rate :
    (1.1438 : ℝ) ^ 19 < 45 / 3.5 ∧ (45 / 3.5 : ℝ) < 1.1439 ^ 19 := by
  constructor <;> norm_num

/-- Mass of the 100-inch Hooker blank: π·1.27²·0.33·2500 kg, between 4170 and 4200 kg. -/
theorem hooker_mass (p : ℝ) (hp : 3.14 < p ∧ p < 3.15) :
    4170 < p * 1.27 ^ 2 * 0.33 * 2500 ∧ p * 1.27 ^ 2 * 0.33 * 2500 < 4200 := by
  obtain ⟨h1, h2⟩ := hp; constructor <;> nlinarith

/-- The 100-inch mirror collects (100/60)² = 25/9 ≈ 2.78 times the light of the 60-inch. -/
theorem light_gathering : ((100 : ℝ) / 60) ^ 2 = 25 / 9 := by norm_num

/-- A 2.54 m plate-glass disc (α = 9·10⁻⁶ /K) grows by 22.86 µm per kelvin. -/
theorem hooker_expansion : (9e-6 : ℝ) * 2.54 = 2.286e-5 := by norm_num

/-- A 950 t/day line making 4 mm glass (density 2500 kg/m³) produces 95 000 m² a day. -/
theorem float_area : (950e3 : ℝ) / (2500 * 0.004) = 95000 := by norm_num

/-- For a 3.3 m wide ribbon this is just under 20 m per minute. -/
theorem float_speed :
    (19.9 : ℝ) < 95000 / (3.3 * 1440) ∧ (95000 : ℝ) / (3.3 * 1440) < 20 := by
  constructor <;> norm_num

/-- India float capacity quoted: 550 + 950 + 950 t/day added to the original lines. -/
theorem india_additions : (550 : ℝ) + 950 + 950 = 2450 := by norm_num

end WikiPhysics.SaintGobain
