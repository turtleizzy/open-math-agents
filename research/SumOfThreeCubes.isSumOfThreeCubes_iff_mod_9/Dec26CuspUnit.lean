import Dec26CuspTest

/-! A polynomial taking the value −1, with a primitive condition in the converse. -/
namespace ThreeCubesResearch.CuspIndex

section
variable {R : Type*} [CommRing R]

def cubicValue (s F v k w : R) : R :=
  let Z := F*k-3*s*v^2
  3*s*F*w^2+12*s*v*Z*w+4*k*Z^2

theorem value_expand (s F v k w : R) :
    cubicValue s F v k w = 4*F^2*k^3+
      3*s*F*(w^2+4*k*v*w-8*k^2*v^2)-36*s^2*v^3*(w-k*v) := by
  unfold cubicValue
  ring

theorem multiply_value {s F v k w z d : R}
    (hz : z=F*k-3*s*v^2) (hd : d= -F*w-2*v*z) :
    F*cubicValue s F v k w=3*s*d^2+4*z^3 := by
  rw [hd,hz]
  unfold cubicValue
  ring

theorem value_coprime {s F v k w : R} (h : cubicValue s F v k w= -1) :
    IsCoprime F (2*(F*k-3*s*v^2)) := by
  unfold cubicValue at h
  exact ⟨-(3*s*w^2),-(6*s*v*w+2*k*(F*k-3*s*v^2)),by linear_combination -h⟩

end

variable {n s F v k w z d : ℤ}

theorem from_coprime (co : IsCoprime F (2*z)) (e : F+3*s*d^2+4*z^3=0) :
    ∃ v k w : ℤ, cubicValue s F v k w= -1 ∧ z=F*k-3*s*v^2 ∧ d= -F*w-2*v*z := by
  have hF : F≠0 := by
    obtain ⟨a,b,h⟩ := co
    intro hf
    rw [hf] at h
    have hh : (2:ℤ) ∣ 1 := ⟨b*z,by linear_combination -h⟩
    norm_num at hh
  have hc := co.pow_right (n:=2)
  obtain ⟨a,b,h⟩ := co
  let v := -b*d
  let w := -a*d
  have hd : d= -F*w-2*v*z := by unfold v w; linear_combination -d*h
  have dv : F ∣ z+3*s*v^2 := by
    apply hc.dvd_of_dvd_mul_left
    refine ⟨-(1+3*s*F*w^2+12*s*v*z*w),?_⟩
    rw [hd] at e
    linear_combination e
  obtain ⟨k,hk⟩ := dv
  have hz : z=F*k-3*s*v^2 := by linear_combination hk
  refine ⟨v,k,w,?_,hz,hd⟩
  apply mul_left_cancel₀ hF
  rw [multiply_value hz hd]
  linear_combination e

theorem value_iff (n s : ℤ) :
    (∃ v k w : ℤ, cubicValue s (s^3-4*n) v k w= -1) ↔
    ∃ x y z : ℤ, x+y=s ∧ n=x^3+y^3+z^3 ∧ IsCoprime (s^3-4*n) (2*z) := by
  constructor
  · rintro ⟨v,k,w,h⟩
    let F := s^3-4*n
    let z := F*k-3*s*v^2
    let d := -F*w-2*v*z
    have co : IsCoprime F (2*z) := value_coprime h
    have hv : F*cubicValue s F v k w=3*s*d^2+4*z^3 := multiply_value rfl rfl
    change cubicValue s F v k w= -1 at h
    rw [h] at hv
    have ht : IsCoprime (2:ℤ) s := by
      obtain ⟨a,b,hb⟩ := co
      unfold F at hb
      exact ⟨b*z-2*a*n,a*s^2,by linear_combination hb⟩
    unfold F at hv
    have hs : 2 ∣ s^2+3*d^2 := by
      apply ht.dvd_of_dvd_mul_left
      exact ⟨2*(n-z^3),by linear_combination -hv⟩
    obtain ⟨p,hp⟩ := Int.two_dvd_mul_add_one s
    obtain ⟨t,ht⟩ := Int.two_dvd_mul_add_one d
    have pp : 2 ∣ s^2+s := ⟨p,by linear_combination hp⟩
    have tt : 2 ∣ d^2+d := ⟨t,by linear_combination ht⟩
    obtain ⟨x,hx⟩ : 2 ∣ s+d := by omega
    rw [show d=2*x-s by omega] at hv
    refine ⟨x,s-x,z,by ring,?_,co⟩
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination hv
  · rintro ⟨x,y,z,rfl,e,co⟩
    obtain ⟨v,k,w,h,_,_⟩ := from_coprime (s:=x+y) (d:=x-y) co
      (by linear_combination -4*e)
    exact ⟨v,k,w,h⟩

#print axioms value_expand
#print axioms multiply_value
#print axioms from_coprime
#print axioms value_iff

end ThreeCubesResearch.CuspIndex
