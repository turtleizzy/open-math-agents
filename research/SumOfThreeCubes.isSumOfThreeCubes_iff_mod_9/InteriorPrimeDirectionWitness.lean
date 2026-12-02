import RamifiedPrimeDirectionSquare

/-! One complete numerical chord in the interior q comparable to H^(3/2).
The target was obtained from the chosen direction. -/
namespace ThreeCubesResearch.InteriorPrimeDirectionWitness
open RamifiedPrimeDirectionSquare SumOfThreeCubes

def target : ℤ := 135829580554698745758023603167
def q : ℕ := 151313059
def u : ℤ := -217373
def h : ℤ := -2504
def t : ℤ := 1676144
def a : ℤ := 182132385784
def b : ℤ := 3758629
def c : ℤ := 2235426546
def H : ℤ := 217376

theorem direction : q.Prime ∧ 1000000 < q ∧ u%3≠0 ∧
    leading u 1 h=(q:ℤ) ∧ H=max (abs u) (max (abs (3-u)) (abs (3*h))) ∧
    H^3≤(q:ℤ)^2 ∧ (q:ℤ)^2≤4*H^3 := by
  norm_num [q,u,h,H,leading]

theorem source : a^3+(-a+9*b)^3+(3*c)^3=27*target ∧ target%9=7 ∧ a%3≠0 := by decide

theorem square : (580282695683931912:ℤ)^2=(middle a b c u 1 h)^2-
    4*(leading u 1 h)*(constant a b c u 1 h) ∧
    (middle a b c u 1 h)%(q:ℤ)=110280101 := by decide

theorem chord : leading u 1 h*t^2 + middle a b c u 1 h*t + constant a b c u 1 h=0 ∧
    a+t*u=3*(-60738687976) ∧ (-a+9*b)+t*(3-u)=3*60751640007 ∧
    3*c+t*(3*h)=3*(-1961638030) := by decide

theorem integral : IsSumOfThreeCubes target :=
  RamifiedPrimeDirectionSquare.represents target a b c u 1 h t source.1 (by decide) chord.1

#print axioms direction
#print axioms square
#print axioms integral
end ThreeCubesResearch.InteriorPrimeDirectionWitness
