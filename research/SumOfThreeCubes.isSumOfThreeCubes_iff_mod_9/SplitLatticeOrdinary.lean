import SplitLatticeQuadratic

/-! Positive split-denominator cancellation with all three numerators prime
to the denominator and, away from the tangent specialization, two different
integral intersections on the same line. -/

namespace ThreeCubesResearch.SplitLatticeOrdinary

open IntegralSecant SumOfThreeCubes

def direction : Vector := ![-1,4,10]
def anchor (s : ℤ) : Vector := ![44646*s^2+14,9567*s^2-3,4-12756*s^2]
def residue (s : ℤ) := 3233646*s^2-1098
def input (s : ℤ) : Vector := onLine (anchor s) direction (residue s) 1063
def output (s : ℤ) : Vector := onLine (anchor s) direction (84*s) 1
def target (s : ℤ) := 87791367408183*s^6+62029376127*s^4+33645357*s^2+2781

theorem direction_prime : Nat.Prime 1063 ∧ 1063%3=1 ∧ total direction=1063 := by decide +kernel

/-- The residual roots are 84s and −84s, while the given rational point
has parameter residue(s)/1063. -/
theorem intersections (s t d : ℤ) :
    total (onLine (anchor s) direction t d)-target s*d^3=
      (1063*t-residue s*d)*(t^2-(84*s)^2*d^2) := by
  simp [total,onLine,anchor,direction,target,residue];ring

theorem source (s : ℤ) : total (input s)=1063^3*target s := by
  have h := intersections s (residue s) 1063
  change total (onLine (anchor s) direction (residue s) 1063)=_
  linear_combination h

theorem two_outputs (s : ℤ) : total (output s)=target s ∧ total (output (-s))=target s := by
  constructor <;> simp [total,output,onLine,anchor,direction,target] <;> ring

theorem distinct_outputs {s : ℤ} (hs : s≠0) : output s≠output (-s) := by
  intro h
  have e := congrFun h 0
  simp [output,onLine,anchor,direction] at e
  omega

def coordinateSum (v : Vector) := v 0+v 1+v 2

theorem different_sums {s : ℤ} (hs : s≠0) : coordinateSum (output s)≠coordinateSum (output (-s)) := by
  intro e
  have val : coordinateSum (output s)-coordinateSum (output (-s))=2184*s := by
    simp [coordinateSum,output,onLine,anchor,direction];ring
  rw [e,sub_self] at val
  omega

/-- No numerator is divisible by the denominator. In particular, no coordinate
permutation can put these inputs on a branch with one divisible coordinate. -/
theorem ordinary (s : ℤ) (i : Fin 3) : ¬(1063:ℤ)∣input s i := by
  have A : input s 0=1063*(41604*s^2+15)+35 := by
    simp [input,onLine,anchor,direction,residue];ring
  have B : input s 1=1063*(21735*s^2-8)+923 := by
    simp [input,onLine,anchor,direction,residue];ring
  have C : input s 2=1063*(17664*s^2-7)+713 := by
    simp [input,onLine,anchor,direction,residue];ring
  fin_cases i
  · change ¬(1063:ℤ)∣input s 0;rw [A];omega
  · change ¬(1063:ℤ)∣input s 1;rw [B];omega
  · change ¬(1063:ℤ)∣input s 2;rw [C];omega

def core (q : ℤ) := 1727997484695265989*q^6+15073138398861*q^4+100936071*q^2+103

theorem core_value (q : ℤ) : target (9*q)=27*core q := by unfold target core;ring

theorem core_forbidden (q : ℤ) : core q≡4 [ZMOD 9] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-191999720521696221*q^6-1674793155429*q^4-11215119*q^2-11,?_⟩
  unfold core;ring

/-- The first two numerators alone are coprime throughout this progression. -/
theorem primitive (t : ℤ) : IsCoprime (input (1988175672*t) 0) (input (1988175672*t) 1) := by
  let H := 109374666909*81*220908408*t^2
  refine ⟨-1177+7245*H,-2481-13868*H,?_⟩
  simp [input,onLine,anchor,direction,residue,H];ring

theorem prime_cancellation (bound : ℤ) : ∃ m : ℤ, ∃ X A B : Vector,
    bound < m ∧ m≡4 [ZMOD 9] ∧ total X=1063^3*(27*m) ∧ IsCoprime (X 0) (X 1) ∧
    (∀ i, ¬(1063:ℤ)∣X i) ∧ total A=27*m ∧ total B=27*m ∧ A≠B ∧ coordinateSum A≠coordinateSum B := by
  let t := |bound|+1
  let q := 220908408*t
  let s := 9*q
  have sdata : s=1988175672*t := by dsimp [s,q];ring
  have eq : target s=27*core q := core_value _
  have qp : 0<q := by dsimp [q,t];positivity
  have sp : s≠0 := by dsimp [s];positivity
  have large : bound < core q := by
    have b := le_abs_self bound
    have qbound : bound < q := by dsimp [q,t]; linarith [abs_nonneg bound]
    have z : q≤q^2 := by nlinarith [mul_nonneg (show 0≤q-1 by omega) qp.le]
    unfold core
    nlinarith [sq_nonneg q,pow_nonneg qp.le 4,pow_nonneg qp.le 6]
  obtain ⟨out,other⟩ := two_outputs s
  exact ⟨core q,input s,output s,output (-s),large,core_forbidden q,(source s).trans (by rw [eq]),
    sdata ▸ primitive t,ordinary s,out.trans eq,other.trans eq,distinct_outputs sp,different_sums sp⟩

theorem seed :
    (15980:ℤ)^3+(-7581)^3+(-6728)^3=1063^3*(27*103) ∧
      27*(103:ℤ)=14^3+(-3)^3+4^3 := by decide +kernel

end ThreeCubesResearch.SplitLatticeOrdinary
