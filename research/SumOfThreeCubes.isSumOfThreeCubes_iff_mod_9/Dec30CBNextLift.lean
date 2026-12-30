import Dec30CBNextSlice

/-! A rational point suffices for the full local grid at every cube-free multiple of three on this slice. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric NX.Toric.Six

set_option maxHeartbeats 2500000

namespace Extract

variable {n m s t : ℤ}

theorem agrees (p : IsCoprime s t) (h : 3∣sextic s t) :
    (s%3=1 ∧ t%3=1) ∨ ((-s)%3=1 ∧ (-t)%3=1) := by
  have c (x : ℤ) : 3∣x^3-x := by
    have j : ∀ u : ZMod 3, u^3-u=0 := by decide
    have k : ((x^3-x:ℤ):ZMod 3)=0 := by push_cast;exact j x
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp k
  have d : 3∣s^3-4*t^3 := by
    apply Int.prime_three.dvd_of_dvd_pow (n:=2)
    obtain ⟨z,e⟩ := h
    exact ⟨z+8*t^6,by unfold sextic at e;linear_combination e⟩
  have cs := c s
  have ct := c t
  by_contra v
  obtain ⟨a,u⟩ : 3∣s := by omega
  obtain ⟨b,w⟩ : 3∣t := by omega
  obtain ⟨i,j,z⟩ := p
  rw [u,w] at z
  have q : 3*(i*a+j*b)=1 := by linear_combination z
  omega

theorem Slice.core (i : Slice n) (h : 3∣n) (j : ¬27∣n) :
    ∃ g k s t m : ℤ, n=g^3*k ∧ Source s t m k := by
  obtain ⟨s,t,q,u,v,w,e⟩ := i.odd (by omega)
  obtain ⟨g,m,k,-,a,b⟩ := numerator w e
  have hk : 3∣k := by
    rw [a] at h
    rcases Int.prime_three.dvd_mul.mp h with p|p
    · obtain ⟨d,z⟩ := Int.prime_three.dvd_of_dvd_pow p
      exact False.elim (j ⟨d^3*k,by rw [a,z];ring⟩)
    exact p
  have f : 3∣sextic s t := b.symm ▸ dvd_mul_of_dvd_right hk _
  rcases agrees v f with ⟨x,y⟩|⟨x,y⟩
  · exact ⟨g,k,s,t,m,a,u,x,y,v,b⟩
  exact ⟨g,k,-s,-t,m,a,by omega,x,y,v.neg_left.neg_right,
    by unfold sextic at b ⊢;linear_combination b⟩

theorem Slice.source (i : Slice n) (h : 3∣n) (f : ∀ g : ℤ, g^3∣n → IsUnit g) :
    ∃ s t m : ℤ, Source s t m n := by
  have j : ¬27∣n := by
    intro v
    have i := Int.isUnit_iff.mp (f 3 (by norm_num;exact v))
    omega
  obtain ⟨g,k,s,t,m,a,b⟩ := i.core h j
  rcases Int.isUnit_iff.mp (f g ⟨k,a⟩) with rfl|rfl
  · exact ⟨s,t,m,by simpa [a] using b⟩
  exact ⟨s,t,-m,b.odd,b.one,b.two,b.prim,by rw [a,b.eqn];ring⟩

theorem Slice.grid (i : Slice n) (h : 3∣n) (f : ∀ g : ℤ, g^3∣n → IsUnit g) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  obtain ⟨s,t,m,p⟩ := i.source h f
  exact p.grid

theorem slice_iff (h : 3∣n) (f : ∀ g : ℤ, g^3∣n → IsUnit g) :
    Slice n ↔ ∃ s t m : ℤ, Source s t m n := by
  exact ⟨fun i => i.source h f,fun ⟨_,_,_,p⟩ => p.slice⟩

theorem Slice.allowed (i : Slice n) (h : 3∣n) (j : ¬27∣n) :
    n%27=12 ∨ n%27=15 := by
  obtain ⟨g,k,s,t,m,e,p⟩ := i.core h j
  obtain ⟨w,x,y,u,v,-⟩ := p.seed
  have z : 3∣k := by omega
  have b : g%3=1 ∨ (-g)%3=1 := by
    by_contra i
    obtain ⟨q,l⟩ : 3∣g := by omega
    exact j ⟨q^3*k,by rw [e,l];ring⟩
  obtain ⟨r,o⟩ := z
  rcases b with b|b
  · obtain ⟨a,f⟩ := cubed b
    have t : 27∣n-k := ⟨a*r,by linear_combination e+r*3*f+(g^3-1)*o⟩
    omega
  obtain ⟨a,f⟩ := cubed b
  have t : 27∣n+k := ⟨-a*r,by linear_combination e-r*3*f+(g^3+1)*o⟩
  omega

#print Slice
#check Slice.grid
#print axioms slice_iff
#print axioms Slice.grid
#print axioms Slice.allowed

end Extract

end ThreeCubesResearch.Bridge
