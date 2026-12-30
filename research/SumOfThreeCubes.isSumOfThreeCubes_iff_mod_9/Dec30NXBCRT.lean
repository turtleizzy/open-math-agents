import Dec30NXBLift

/-! A support criterion for the new slope, including powers of two. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Binary

def Supports (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p∣m → PrimeClass p

theorem combine {a b x y : ℤ} (c : IsCoprime a b) (i : a∣x^2-465) (j : b∣y^2-465) :
    ∃ r : ℤ, a*b∣r^2-465 := by
  obtain ⟨u,v,p⟩ := c
  let r := x*v*b+y*u*a
  refine ⟨r,(show IsCoprime a b from ⟨u,v,p⟩).mul_dvd ?_ ?_⟩
  · obtain ⟨m,s⟩ := i
    have e : r-x=a*u*(y-x) := by unfold r;linear_combination x*p
    exact ⟨m+u*(y-x)*(r+x),by linear_combination s+(r+x)*e⟩
  obtain ⟨m,s⟩ := j
  have e : r-y=b*v*(x-y) := by unfold r;linear_combination y*p
  exact ⟨m+v*(x-y)*(r+y),by linear_combination s+(r+y)*e⟩

theorem resolve : ∀ m : ℕ, Supports m → (∃ x : ℤ, (m:ℤ)∣x^2-465) ∧ ¬3∣m.totient := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
  · intro p n hp hn h
    have j := h p hp (dvd_pow_self _ hn.ne')
    refine ⟨by push_cast;exact lift hp j n,?_⟩
    rw [Nat.totient_prime_pow hp hn]
    intro v
    have := j.1
    rcases Nat.prime_three.dvd_mul.mp v with u|u
    · have := Nat.prime_three.dvd_of_dvd_pow u
      omega
    omega
  · intro h
    exact False.elim ((show ¬PrimeClass 5 by intro i;exact i.2.1 rfl)
      (h 5 (by decide) (dvd_zero _)))
  · intro _
    exact ⟨⟨0,by simp⟩,by simp⟩
  intro a b _ _ c i j h
  obtain ⟨⟨x,l⟩,u⟩ := i (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b))
  obtain ⟨⟨y,k⟩,v⟩ := j (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a))
  have e : IsCoprime (a:ℤ) b := Int.isCoprime_iff_nat_coprime.mpr (by simpa using c)
  rw [Nat.totient_mul c, Nat.cast_mul]
  exact ⟨combine e l k,fun z => (Nat.prime_three.dvd_mul.mp z).elim u v⟩

theorem split_of {w : ℤ} (h : w%9=4) (i : Supports w.natAbs) : Split w := by
  have f : IsCoprime 5 w := by
    rw [Int.isCoprime_iff_nat_coprime]
    change Nat.Coprime 5 w.natAbs
    rw [(by decide : Nat.Prime 5).coprime_iff_not_dvd]
    exact fun z => (i 5 (by decide) z).2.1 rfl
  have j : Supports (4*w.natAbs) := by
    intro p hp hd
    rcases hp.dvd_mul.mp hd with a|a
    · have t := hp.dvd_of_dvd_pow (show p∣2^2 from a)
      rw [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two] at t
      subst p
      exact ⟨rfl,by decide,1,by decide⟩
    exact i _ hp a
  obtain ⟨x,k⟩ := (resolve _ j).1
  have q : 4*w∣x^2-465 := Int.natAbs_dvd.mp (by simpa using k)
  have t : IsCoprime 3 w := ⟨-(w/3),1,by omega⟩
  have c : IsCoprime 3 (4*w) := (show IsCoprime (3:ℤ) 4 from
    ⟨-1,1,by decide⟩).mul_right t
  obtain ⟨y,z⟩ := combine c (x:=0) (by decide) q
  exact ⟨h,f,⟨y,by rwa [show 4*(3*w)=3*(4*w) by ring]⟩,(resolve _ i).2⟩

theorem supported_grid {n w : ℤ} (h : w%9=4) (e : n=3*w ∨ n= -(3*w))
    (i : Supports w.natAbs) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) :=
  (split_of h i).grid e

#print PrimeClass
#print Supports
#check supported_grid
#print axioms supported_grid
end Toric.Binary

end ThreeCubesResearch.NX
