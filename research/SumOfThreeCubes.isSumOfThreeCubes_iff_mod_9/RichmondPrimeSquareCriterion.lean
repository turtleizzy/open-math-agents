import FixedDenominatorPrimeDirection
import Mathlib

/-! An explicit sufficient prime and square condition for the original
three-cubes declaration. The seed and its exact denominator depend only on n. -/
namespace ThreeCubesResearch.RichmondPrimeSquareCriterion
open CubeDescentFamily FixedDenominatorPrimeDirection SumOfThreeCubes

def D (n : ℤ) := 9*n^2-3*n+1
def P (n : ℤ) : Vector := ![(3*n+1)*D n,9*n-(3*n+1)*D n,9*n*(1-3*n)]
def coefficient (n : ℤ) (W : Vector) :=
  3*(D n)^2*(n+total W)+polar (P n) W+3*D n*polar W (P n)
def second (n : ℤ) (W : Vector) := D n*(n-2*total W)-polar W (P n)

theorem seed (n : ℤ) : total (P n)=n*(3*D n)^3 := by
  change ((3*n+1)*D n)^3+(9*n-(3*n+1)*D n)^3+(9*n*(1-3*n))^3=_
  unfold D
  ring

theorem positive (n : ℤ) : 0<D n := by unfold D;nlinarith [sq_nonneg (6*n-1)]

theorem primitive (n : ℤ) {p : ℤ} (hp : Prime p) (pd : p∣3*D n) :
    ∃ i : Fin 3, ¬p∣P n i := by
  rcases hp.dvd_mul.mp pd with p3 | pD
  · refine ⟨0,?_⟩
    intro h
    have explicit : P n 0=(3*n)^3+1 := by change (3*n+1)*D n=_;unfold D;ring
    rw [explicit] at h
    have pn : p∣(3*n)^3 := (dvd_mul_of_dvd_left p3 n).trans (dvd_pow_self _ (by decide : 3≠0))
    exact hp.not_dvd_one ((dvd_add_right pn).mp h)
  · refine ⟨1,?_⟩
    intro one
    have z : p∣(3*n+1)*D n := dvd_mul_of_dvd_right pD _
    change p∣9*n-(3*n+1)*D n at one
    have t : p∣3*(3*n) := by rw [show 3*(3*n)=9*n by ring];exact (dvd_sub_left z).mp one
    have pn : p∣3*n := (hp.dvd_mul.mp t).elim (fun h => dvd_mul_of_dvd_left h _) id
    have oneD : D n=(3*n)*(3*n-1)+1 := by unfold D;ring
    rw [oneD] at pD
    exact hp.not_dvd_one ((dvd_add_right (dvd_mul_of_dvd_left pn _)).mp pD)

theorem parity (n : ℤ) : ((P n 1:ℤ):ZMod 2)=1 ∧ ((P n 2:ℤ):ZMod 2)=0 := by
  change ((9*n-(3*n+1)*D n:ℤ):ZMod 2)=1 ∧ ((9*n*(1-3*n):ℤ):ZMod 2)=0
  unfold D
  push_cast
  generalize (n:ZMod 2)=x
  revert x
  decide

def has_split_prime (n : ℤ) := ∃ (W : Vector) (k S : ℤ),
  3*k=n+total W ∧ Prime (coefficient n W) ∧ S^2=(second n W)^2-4*coefficient n W*k

theorem integral (n : ℤ) (h : has_split_prime n) : IsSumOfThreeCubes n := by
  obtain ⟨W,k,S,ck,prime,square⟩ := h
  let d := 3*D n
  let V := from_offset d (P n) W
  let O := base W
  have src : total (old d O V)=n*d^3 := by dsimp [O,V];rw [offset_source];exact seed n
  have lc : leading n d O V=3*coefficient n W := by
    dsimp [d,O,V,coefficient]
    rw [old_three]
  have mc : middle n d O V=3*second n W := by
    dsimp [d,O,V,middle,constant,second,total,polar,base,from_offset,point]
    ring
  have nc : constant n O=3*k := by dsimp [O,constant,base,total] at *;linear_combination -ck
  apply represents n d O V src (g:=3) (q:=coefficient n W) (S:=3*S) (by decide) prime lc ⟨_,mc⟩ ⟨_,nc⟩
  rw [mc,nc,lc]
  linear_combination 9*square

theorem reduces (h : ∀ n : ℤ, ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) →
    (¬∃ b : ℤ,n=b^3) → has_split_prime n) :
    type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9 := by
  intro n
  refine ⟨mod_9_of_isSumOfThreeCubes n,?_⟩
  intro hn
  by_cases cube : ∃b : ℤ,n=b^3
  · obtain ⟨b,rfl⟩ := cube
    exact ⟨b,0,0,by ring⟩
  · exact integral n (h n hn cube)

#print axioms seed
#print axioms primitive
#print axioms parity
#print axioms integral
#print axioms reduces
end ThreeCubesResearch.RichmondPrimeSquareCriterion
