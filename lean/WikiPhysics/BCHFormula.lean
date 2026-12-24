import WikiPhysics.Basic

/-!
# Baker–Campbell–Hausdorff formula — commutator identities and the Thomas half

Part 1 (exact algebra, any ring). The degree-3 and degree-4 parts of log(e^X e^Y), obtained
from the power series, are commutators:
* `z3_is_commutator`: X²Y + XY² − 2XYX + Y²X + YX² − 2YXY = [X,[X,Y]] + [Y,[Y,X]];
* `z4_is_commutator`: X²Y² − 2XYXY − Y²X² + 2YXYX = −[Y,[X,[X,Y]]];
* `z2_is_commutator`: the degree-2 part ½(X² + 2XY + Y²) − ½(X + Y)² equals ½[X,Y].

Part 2 (experiment). BCH applied to two non-collinear boosts gives a rotation (the Wigner–Thomas
rotation), which halves the spin–orbit coupling: it enters as (g − 1) instead of g.
Experimental axiom: the hydrogen 2P₃/₂ − 2P₁/₂ interval, 10969.04 MHz, from the measured
2S₁/₂ − 2P₃/₂ interval (9911.20 MHz) plus the Lamb shift (1057.84 MHz), with *our* bar ± 0.05 MHz
(wider than the quoted experimental uncertainties, to cover the higher-order corrections that the
formula below omits).
Theory: ν = (α² R∞ c / 16)(1 + 5α²/8 + 2aₑ) · μ/mₑ, where 1 + 2aₑ comes from g − 1 with
g = 2(1 + aₑ). α, R∞ c and aₑ are taken as given constants (CODATA), not derived.
* `fine_structure_within`: the theory lies inside the bar;
* `no_thomas_excluded`: without the Thomas half (spin–orbit ∝ g) the interval would be twice as
  large, which the bar excludes;
* `no_anomaly_excluded`: with Thomas but with g = 2 exactly (aₑ = 0) the theory misses by 25 MHz.
-/

namespace WikiPhysics.BCHFormula

section algebra
variable {A : Type*} [Ring A]

def cm (x y : A) : A := x * y - y * x

theorem z3_is_commutator (X Y : A) :
    X * X * Y + X * Y * Y - 2 * (X * Y * X) + Y * Y * X + Y * X * X - 2 * (Y * X * Y) =
      cm X (cm X Y) + cm Y (cm Y X) := by
  simp only [cm]; noncomm_ring

theorem z4_is_commutator (X Y : A) :
    X * X * Y * Y - 2 * (X * Y * X * Y) - Y * Y * X * X + 2 * (Y * X * Y * X) =
      -cm Y (cm X (cm X Y)) := by
  simp only [cm]; noncomm_ring

theorem z2_is_commutator (X Y : A) :
    (X * X + 2 * (X * Y) + Y * Y) - (X + Y) * (X + Y) = cm X Y := by
  simp only [cm]; noncomm_ring

end algebra

def alpha : ℝ := 7.2973525643e-3
def Rc : ℝ := 3.2898419603e9      -- R∞ c in MHz
def ae : ℝ := 1.15965218e-3
noncomputable def mr : ℝ := 1 / (1 + 5.446170e-4)  -- μ / mₑ for hydrogen

noncomputable def nuTheory : ℝ := alpha ^ 2 * Rc / 16 * (1 + 5 * alpha ^ 2 / 8 + 2 * ae) * mr
noncomputable def nuNoAnomaly : ℝ := alpha ^ 2 * Rc / 16 * (1 + 5 * alpha ^ 2 / 8) * mr
noncomputable def nuNoThomas : ℝ := 2 * nuTheory

def barFS : Bar := ⟨10969.04 - 0.05, 10969.04 + 0.05⟩
axiom nuFS : ℝ
axiom nuFS_measured : barFS.mem nuFS

theorem fine_structure_within : barFS.mem nuTheory := by
  unfold Bar.mem nuTheory alpha Rc ae mr barFS
  constructor <;> norm_num

theorem no_thomas_excluded : ¬ barFS.mem nuNoThomas := by
  unfold Bar.mem nuNoThomas nuTheory alpha Rc ae mr barFS
  rintro ⟨-, h⟩; norm_num at h

theorem no_anomaly_excluded : ¬ barFS.mem nuNoAnomaly := by
  unfold Bar.mem nuNoAnomaly alpha Rc mr barFS
  rintro ⟨h, -⟩; norm_num at h

end WikiPhysics.BCHFormula
