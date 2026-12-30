import Dec30NXSixLeg

/-! A prime support criterion for a grid of individual local cubes at levels congruent to twelve up to sign. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Six

def Supports (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p∣m → Classes p

theorem combine {a b x y : ℤ} (c : IsCoprime a b) (i : a∣x^2-6) (j : b∣y^2-6) :
    ∃ r : ℤ, a*b∣r^2-6 := by
  obtain ⟨u,v,p⟩ := c
  let r := x*v*b+y*u*a
  refine ⟨r,(show IsCoprime a b from ⟨u,v,p⟩).mul_dvd ?_ ?_⟩
  · obtain ⟨m,s⟩ := i
    have e : r-x=a*u*(y-x) := by unfold r;linear_combination x*p
    exact ⟨m+u*(y-x)*(r+x),by linear_combination s+(r+x)*e⟩
  obtain ⟨m,s⟩ := j
  have e : r-y=b*v*(x-y) := by unfold r;linear_combination y*p
  exact ⟨m+v*(x-y)*(r+y),by linear_combination s+(r+y)*e⟩

theorem resolve : ∀ m : ℕ, Supports m → (∃ x : ℤ, (m:ℤ)∣x^2-6) ∧ ¬3∣m.totient := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
  · intro p n hp hn h
    have j := h p hp (dvd_pow_self _ hn.ne')
    refine ⟨by push_cast;exact lift hp j n,?_⟩
    rw [Nat.totient_prime_pow hp hn]
    intro v
    unfold Classes at j
    rcases Nat.prime_three.dvd_mul.mp v with u|u
    · have := Nat.prime_three.dvd_of_dvd_pow u
      omega
    omega
  · intro h
    exact False.elim ((show ¬Classes 2 by unfold Classes;decide)
      (h 2 Nat.prime_two (dvd_zero _)))
  · intro _
    exact ⟨⟨0,by simp⟩,by simp⟩
  intro a b _ _ c i j h
  obtain ⟨⟨x,l⟩,u⟩ := i (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b))
  obtain ⟨⟨y,k⟩,v⟩ := j (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a))
  have e : IsCoprime (a:ℤ) b := Int.isCoprime_iff_nat_coprime.mpr (by simpa using c)
  rw [Nat.totient_mul c, Nat.cast_mul]
  exact ⟨combine e l k,fun z => (Nat.prime_three.dvd_mul.mp z).elim u v⟩

theorem split_of {w : ℤ} (h : w%9=4) (i : Supports w.natAbs) : Split w := by
  have l : ¬2∣w.natAbs := fun e => (show ¬Classes 2 by unfold Classes;decide)
    (i 2 Nat.prime_two e)
  obtain ⟨⟨x,k⟩,v⟩ := resolve _ i
  exact ⟨h,by omega,⟨x,Int.natAbs_dvd.mp k⟩,v⟩

theorem supported_grid {n w : ℤ} (h : w%9=4) (e : n=3*w ∨ n= -(3*w))
    (i : Supports w.natAbs) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) :=
  (split_of h i).grid e

#print Classes
#print Supports
#check supported_grid
#print axioms supported_grid
end Toric.Six

end ThreeCubesResearch.NX
