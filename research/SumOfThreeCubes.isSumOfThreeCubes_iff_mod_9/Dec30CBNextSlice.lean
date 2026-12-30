import Dec30CBNextGrid

/-! Rational points on the original three-cube conic and primitive sextic parameters. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric NX.Toric.Six

set_option maxHeartbeats 2500000

namespace Extract

def Slice (n : ℤ) : Prop :=
  ∃ x y z : ℚ, x^3+y^3+z^3=n ∧ z^2+2*x*y=0

variable {n s t m : ℤ} {x y z q : ℚ}

theorem Source.slice (i : Source s t m n) : Slice n := by
  have nz : m≠0 := by
    intro k
    have f := residue i.one i.two
    rw [i.eqn,k] at f
    norm_num at f
  have e : ((sextic s t : ℤ):ℚ)=(m:ℚ)^3*n := by exact_mod_cast i.eqn
  unfold sextic at e
  push_cast at e
  refine ⟨(s:ℚ)^2/m,-2*(t:ℚ)^2/m,-2*(s:ℚ)*t/m,?_,?_⟩
  · field_simp
    linear_combination e
  field_simp
  ring

theorem chart (xx : x≠0) (e : x^3+y^3+z^3=n) (c : z^2+2*x*y=0) :
    ∃ (s t : ℤ) (q : ℚ), IsCoprime s t ∧ q≠0 ∧
      (n:ℚ)=q^3*(sextic s t:ℤ) := by
  let a := -z/(2*x)
  let s : ℤ := a.den
  let t := a.num
  have st : IsCoprime s t := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [s,t] using a.reduced.symm
  have sn : s≠0 := by unfold s;exact_mod_cast a.den_ne_zero
  have k : (t:ℚ)/s= -z/(2*x) := by unfold s t;exact_mod_cast a.num_div_den
  have j : 2*x*t= -z*s := by field_simp at k;linear_combination k
  let r := x/(s:ℚ)^2
  have h₁ : x=r*s^2 := by unfold r;field_simp
  have h₃ : z= -2*r*s*t := by unfold r;field_simp;linear_combination j
  have h₂ : y= -2*r*t^2 := by
    apply mul_left_cancel₀ (show 2*x≠0 by positivity)
    rw [h₁,h₃] at c
    rw [h₁]
    linear_combination c
  refine ⟨s,t,r,st,by unfold r;positivity,?_⟩
  rw [←e,h₁,h₂,h₃]
  unfold sextic
  push_cast
  ring

theorem Slice.odd (i : Slice n) (nz : n≠0) :
    ∃ (s t : ℤ) (q : ℚ), s%2=1 ∧ IsCoprime s t ∧ q≠0 ∧
      (n:ℚ)=q^3*(sextic s t:ℤ) := by
  obtain ⟨x,y,z,e,c⟩ := i
  obtain ⟨s,t,r,st,rn,g⟩ : ∃ (s t : ℤ) (r : ℚ), IsCoprime s t ∧ r≠0 ∧
      (n:ℚ)=r^3*(sextic s t:ℤ) := by
    by_cases h : x≠0
    · exact chart h e c
    push Not at h
    have k : y≠0 := by
      intro v
      have j : z=0 := by simpa [h] using c
      exact nz (by simpa [h,v,j] using e.symm)
    exact chart (z:=z) (y:=x) k (by linear_combination e) (by linear_combination c)
  by_cases h : s%2=1
  · exact ⟨s,t,r,h,st,rn,g⟩
  obtain ⟨a,l⟩ : 2∣s := by omega
  have ot : t%2=1 := by
    obtain ⟨u,v,w⟩ := st
    by_contra ht
    obtain ⟨b,y⟩ : 2∣t := by omega
    rw [l,y] at w
    have j : 2*(u*a+v*b)=1 := by linear_combination w
    omega
  have q : IsCoprime t (-a) :=
    (st.symm.of_isCoprime_of_dvd_right (show a∣s from ⟨2,by omega⟩)).neg_right
  refine ⟨t,-a,-2*r,ot,q,by positivity,?_⟩
  rw [g,l]
  unfold sextic
  push_cast
  ring

theorem numerator (qn : q≠0) (e : (n:ℚ)=q^3*(sextic s t:ℤ)) :
    ∃ g m k : ℤ, g≠0 ∧ n=g^3*k ∧ sextic s t=m^3*k := by
  let g := q.num
  let m : ℤ := q.den
  have p : IsCoprime g m := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [g,m] using q.reduced
  have gn : g≠0 := Rat.num_ne_zero.mpr qn
  have r : m^3*n=g^3*sextic s t := by
    rw [←q.num_div_den] at e
    have := q.den_ne_zero
    field_simp at e
    rw [mul_comm (m^3)]
    unfold g m
    exact_mod_cast e
  obtain ⟨k,h⟩ := (p.pow (m:=3) (n:=3)).dvd_of_dvd_mul_left
    (show g^3∣m^3*n from ⟨_,r⟩)
  refine ⟨g,m,k,gn,h,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 gn)
  linear_combination -r+m^3*h

#print axioms Source.slice
#print axioms Slice.odd
#print axioms numerator

end Extract

end ThreeCubesResearch.Bridge
