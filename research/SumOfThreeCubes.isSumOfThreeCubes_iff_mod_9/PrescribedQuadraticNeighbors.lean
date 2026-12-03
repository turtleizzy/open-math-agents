import PairSumFibers

/-! A unit pair sum at all places, the split quadratic-shift identity, and
a separate unconditional polynomial family for every prescribed offset. -/
namespace ThreeCubesResearch.PrescribedQuadraticNeighbors
open PairSumFibers

def sign (n : ℤ) : ℤ := if n%9=1 ∨ n%9=3 ∨ n%9=7 then -1 else 1

theorem sign_unit (n : ℤ) : sign n=1 ∨ sign n= -1 := by unfold sign; split <;> simp

private theorem three (n : ℤ) (h4 : n%9≠4) (h5 : n%9≠5) :
    ∃ X Z : ℤ_[3], X^3+(((sign n:ℤ):ℤ_[3])-X)^3+Z^3=n := by
  have table : ∀ i : Fin 27, i.val%9≠4 → i.val%9≠5 →
      ∃ (a : Fin 3) (c : Fin 9), c.val%3≠0 ∧
         (a.val:ZMod 27)^3+((sign (i.val:ℤ):ℤ)-a.val:ZMod 27)^3+
         (c.val:ZMod 27)^3=i.val := by decide +kernel
  let i : Fin 27 := ⟨(n%27).toNat,by omega⟩
  have hi : (i.val:ℤ)=n%27 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have h1 : i.val%9≠4 ∧ i.val%9≠5 := by omega
  obtain ⟨a,c,hc,he⟩ := table i h1.1 h1.2
  have hsign : sign (i.val:ℤ)=sign n := by unfold sign; rw [show (i.val:ℤ)%9=n%9 by omega]
  have ieq : (i.val:ZMod 27)=(n:ZMod 27) := by
    rw [←Int.cast_natCast (R:=ZMod 27),hi]; exact ZMod.intCast_mod n 27
  rw [hsign,ieq] at he
  let N := n-(a.val:ℤ)^3-(sign n-a.val)^3
  obtain ⟨z,hz⟩ := three_lift N (c.val:ℤ) (by omega) (by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).1
    dsimp [N]; push_cast; linear_combination he)
  refine ⟨a.val,z,?_⟩
  dsimp [N] at hz; push_cast at hz; linear_combination hz

private theorem two (n : ℤ) :
    ∃ X Z : ℤ_[2], X^3+(((sign n:ℤ):ℤ_[2])-X)^3+Z^3=n := by
  have tab : ∀ N : ZMod 2, ∃ x z : ZMod 2,
      x^3+(1-x)^3+z^3=N ∧ (3*z^2≠0 ∨ 3*1*(2*x-1)≠0) := by decide
  have hs : (sign n:ZMod 2)=1 := by rcases sign_unit n with h|h <;> rw [h] <;> decide
  obtain ⟨x,z,he,hder⟩ := tab (n:ZMod 2)
  exact lift_fiber n (sign n) x z (by rwa [hs]) (by rwa [hs])

theorem all_places (n : ℤ) (h4 : n%9≠4) (h5 : n%9≠5)
    (p : ℕ) [Fact p.Prime] :
    ∃ X Z : ℤ_[p], X^3+(((sign n:ℤ):ℤ_[p])-X)^3+Z^3=n := by
  by_cases hp3 : p=3
  · subst p; exact three n h4 h5
  by_cases hp2 : p=2
  · subst p; exact two n
  have prime : Nat.Prime p := Fact.out
  have hp5 : 5≤p := by by_contra! hh; interval_cases p <;> norm_num at *
  have hs : (sign n:ZMod p)≠0 := by rcases sign_unit n with h|h <;> simp [h]
  obtain ⟨x,z,he,hder⟩ := good_reduction hp5 (n:ZMod p) (sign n) hs
  exact lift_fiber n (sign n) x z he hder

theorem shifted_local (n D t : ℤ) (h4 : n%9≠4) (h5 : n%9≠5)
    (p : ℕ) [Fact p.Prime] :
    ∃ X Z : ℤ_[p], X^3+(((sign n:ℤ):ℤ_[p])-X)^3+Z^3=
     ((n+3*sign n*(6*D*t)^2:ℤ):ℤ_[p]) := by
  let N := n+3*sign n*(6*D*t)^2
  have hN : N%9=n%9 := by
    dsimp [N]
    rw [show 3*sign n*(6*D*t)^2=9*(12*sign n*D^2*t^2) by ring]
    omega
  have hs : sign N=sign n := by unfold sign; rw [hN]
  simpa only [hs] using all_places N (by omega) (by omega) p

theorem factorization {R : Type*} [CommRing R] (a b Z T n : R)
    (h : 3*(a+b)*(b-a)*T=Z^3+a^3+b^3-n) :
    (T+a)^3+(-T+b)^3+Z^3=n+3*(a+b)*T^2 := by linear_combination -h

theorem cubic_obstruction {R : Type*} [CommRing R] (a b : R) :
    4*(a^3+b^3)=(a+b)^3+3*(a+b)*(b-a)^2 := by ring

theorem offset (h z t : ℤ) (ht : 3*t=z^3+2-h) :
    (t+3)^3+(-t)^3+z^3=h+(z^3+7-h)^2 := by
  have e : z^3=3*t-2+h := by linarith
  rw [e]; ring

theorem sample :
    (9668:ℤ)^3+(-9669)^3+(-82)^3=7-108*1613^2 ∧
     Nat.Prime 1613 ∧ 1613%5=3 := by norm_num

end ThreeCubesResearch.PrescribedQuadraticNeighbors
#print axioms ThreeCubesResearch.PrescribedQuadraticNeighbors.all_places
#print axioms ThreeCubesResearch.PrescribedQuadraticNeighbors.shifted_local
#print axioms ThreeCubesResearch.PrescribedQuadraticNeighbors.factorization
#print axioms ThreeCubesResearch.PrescribedQuadraticNeighbors.cubic_obstruction
#print axioms ThreeCubesResearch.PrescribedQuadraticNeighbors.offset

#print axioms ThreeCubesResearch.PrescribedQuadraticNeighbors.sample
