import PrimeDenominatorClasses

/-! A moving chord connecting an integer triple to an exact denominator-two
triple with the same cube sum.  One ruling supplies arbitrarily large prime
cofactors for 114 under the named published prime-value theorem. -/
namespace ThreeCubesResearch.DyadicSplitRuling

open PrimeDenominatorForms PrimeDenominatorClasses

def F (x y z : ℤ) := x^3+y^3+z^3

theorem split_identity (x y z h : ℤ) :
    let A := 4*x+16*h
    let B := 4*y+21*h
    let C := 4*z-25*h
    4*(F (2*x+16*h) (2*y+21*h) (2*z-25*h)-8*F x y z) =
      3*h*((4*A-5*C)*(4*A+5*C)-21*(6*h-B)*(6*h+B)) := by
  dsimp [F]; ring

def g := form 497131631 (-2093985108) 2969761788 (-1412574228)
def u (s t : ℤ) := 3730*s-5130*t
def v (s t : ℤ) := 1669*s-2964*t
def w (s t : ℤ) := 505*s+228*t
def h (s t : ℤ) := -261*s+456*t

theorem sums (s t : ℤ) :
    F (u s t) (v s t) (w s t)=114*g s t ∧
    F (2*u s t+16*h s t) (2*v s t+21*h s t) (2*w s t-25*h s t)=8*(114*g s t) := by
  constructor <;> simp only [F,u,v,w,h,g,form] <;> ring

private theorem irreducibility : Irreducible
    (polynomial 497131631 (-2093985108) 2969761788 (-1412574228)) := by
  apply irred_of_nonzero (by norm_num)
  intro s t ht haz
  have eq := (sums s t).1
  change g s t=0 at haz
  rw [haz,mul_zero] at eq
  have plane : 16468*u s t+(-30185)*v s t+(-21875)*w s t=0 := by unfold u v w; ring
  obtain ⟨hu,hv,_⟩ := TangentAtInfinity.zero_at_infinity (by decide) (by decide) (by decide) eq plane
  unfold u at hu; unfold v at hv
  exact ht (by omega)

/-- The second raw numerator is odd, so the displayed half representation
has exact common denominator two. The same datum gives its integral partner. -/
theorem prime_partners (pv : TranslatedPrimeValues) (B : ℕ) :
    ∃ (p : ℕ) (x y z k : ℤ), p.Prime ∧ B<p ∧ Odd k ∧ F x y z=114*p ∧
      F (2*x+16*k) (2*y+21*k) (2*z-25*k)=8*(114*p) ∧ Odd (2*y+21*k) := by
  have cop : IsCoprime (497131631:ℤ) (-1412574228) := by
    norm_num [Int.isCoprime_iff_gcd_eq_one]
  have free (p : ℕ) (hp : p.Prime) : ∃ x y : ℤ, ¬(p:ℤ) ∣ g (1+2*x) (0+2*y) := by
    by_contra! all
    have h0 := all 0 0
    have h1 := all 0 1
    have endpoint : IsCoprime (g (1+2*0) (0+2*0)) (g (1+2*0) (0+2*1)) := by
      norm_num [g,form,Int.isCoprime_iff_gcd_eq_one]
    exact (Int.prime_iff_natAbs_prime.2 (by simpa using hp) : Prime (p:ℤ)).not_isUnit
      (endpoint.isUnit_of_dvd' h0 h1)
  obtain ⟨p,a,b,pr,large,eq⟩ := pv _ _ _ _ (by decide) cop irreducibility 2 1 0 (by decide) free B
  let s : ℤ := 1+2*a
  let t : ℤ := 2*b
  have eg : g s t=p := by simpa [g,s,t] using eq
  obtain ⟨f,pair⟩ := sums s t
  rw [eg] at f pair
  have oh : Odd (h s t) := ⟨-131-261*a+456*b,by dsimp [h,s,t]; ring⟩
  refine ⟨p,u s t,v s t,w s t,h s t,pr,large,oh,f,pair,?_⟩
  obtain ⟨j,hj⟩ := oh
  exact ⟨v s t+21*j+10,by rw [hj]; ring⟩

theorem explicit_partners : F 3730 1669 505=114*497131631 ∧
    F 3284 (-2143) 7535=8*(114*497131631) ∧ Odd (-2143:ℤ) := by
  norm_num [F,Int.odd_iff]

#print axioms split_identity
#print axioms prime_partners
#print axioms explicit_partners
end ThreeCubesResearch.DyadicSplitRuling
