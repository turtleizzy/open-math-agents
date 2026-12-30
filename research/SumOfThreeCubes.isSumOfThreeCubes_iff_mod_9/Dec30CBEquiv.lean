import Dec30CBTest

/-! An exact existential test for noncube levels outside the two elementary cases. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

variable {n x y z : ℤ}

def Admits (n a b d : ℤ) : Prop :=
  ∃ s z i j : ℤ, s≠0 ∧ s*z=n*d ∧ i ∣ n-z^3 ∧ 2 ∣ i-j ∧
    quartic (n*a+n*b) ((n*a-n*b)^2) (n*s^3-(n*d)^3) (s*i)=0 ∧
    2*(n*a-n*b)*(s*i)*(s*j)=coef (n*a+n*b) ((n*a-n*b)^2) (n*s^3-(n*d)^3) (s*i)

def Witness (n : ℤ) :=
  ∃ a b c d : ℤ, Row n a b c d ∧ d≠0 ∧ a≠b ∧ Admits n a b d

theorem natural (nc : ∀ q : ℤ, n≠q^3) (eq : x^3+y^3+z^3=n)
    (xn : x≠0) (yn : y≠0) (zn : z≠0) (ne : x≠y) : Witness n := by
  have nn : n≠0 := by simpa using nc 0
  have inc : StrictMono (fun m : ℤ => m^3) := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow
  have xy : x^3≠y^3 := inc.injective.ne ne
  let s := n*x*y
  let d := x*y*z
  have sn : s≠0 := mul_ne_zero (mul_ne_zero nn xn) yn
  have i : s*z=n*d := by unfold s d;ring
  have e : n*x^3≠n*y^3 := fun h => xy (mul_left_cancel₀ nn h)
  refine ⟨x^3,y^3,z^3,d,⟨eq,by unfold d;ring⟩,by unfold d;positivity,xy,s,z,?_⟩
  obtain ⟨t,v,k⟩ := (certificate sn i e (nc z).symm).mp
    ⟨x,y,⟨sn,i,by unfold s;ring⟩,eq⟩
  exact ⟨t,v,sn,i,k⟩

theorem criterion (nc : ∀ q : ℤ, n≠q^3) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔
    (∃ x y : ℤ, x^3+y^3=n) ∨ (∃ x : ℤ, 3*x^3=n) ∨ Witness n := by
  constructor
  · rintro ⟨x,y,z,e⟩
    by_cases i : x=0
    · exact .inl ⟨y,z,by simpa [i] using e⟩
    by_cases j : y=0
    · exact .inl ⟨x,z,by simpa [j] using e⟩
    by_cases k : z=0
    · exact .inl ⟨x,y,by simpa [k] using e⟩
    right
    by_cases t : x=y
    · by_cases l : y=z
      · rw [t,l] at e
        exact .inl ⟨z,by linear_combination e⟩
      exact .inr (natural nc (by linear_combination e) j k i l)
    exact .inr (natural nc e i j k t)
  rintro (⟨x,y,e⟩|⟨x,e⟩|⟨a,b,c,d,_,_,u,s,z,i,j,h,m,f⟩)
  · exact ⟨x,y,0,by simpa using e⟩
  · exact ⟨x,x,x,by linear_combination e⟩
  have nn : n≠0 := by simpa using nc 0
  have v : n*a≠n*b := fun t => u (mul_left_cancel₀ nn t)
  obtain ⟨x,y,_,e⟩ := (certificate h m v (nc z).symm).mpr ⟨i,j,f⟩
  exact ⟨x,y,z,e⟩

#print axioms natural
#print axioms criterion

end ThreeCubesResearch.Bridge
