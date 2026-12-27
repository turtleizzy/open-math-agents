import Dec26GUFlexDen

/-! Separate the split denominator of w from the denominator of the
associated point.  All statements use coprime integer fractions. -/

namespace ThreeCubesResearch.GUFlex
open Flex

variable {a b h g t d y : ℤ} {k w c v : ℚ}

structure Scale (a b d y : ℤ) (k : ℚ) : Prop where
  pos : 0<d
  div : d ∣ a
  cp : IsCoprime y (b*d)
  eq : (y:ℚ)=b*d*(2*k)

theorem Lift.scale (l : Lift a b h g t k) (r : Reduced a b w) :
    ∃ d y : ℤ, Scale a b d y k := by
  let x := (b:ℚ)*(2*k)
  let d := (x.den:ℤ)
  let y := x.num
  have f : (y:ℚ)=b*d*(2*k) := by
    change (x.num:ℚ)=(b:ℚ)*(x.den:ℤ)*(2*k)
    rw [←Rat.mul_den_eq_num]
    unfold x
    push_cast
    ring
  have e : a*y=t*d := by
    apply (Int.cast_inj (α:=ℚ)).mp
    push_cast
    rw [l.eq,f]
    ring
  have cp : IsCoprime y d := x.isCoprime_num_den
  have da : d∣a :=
    cp.symm.dvd_of_dvd_mul_right ⟨t,by linear_combination e⟩
  have yt : y∣t :=
    cp.dvd_of_dvd_mul_right ⟨a,by linear_combination -e⟩
  exact ⟨d,y,by unfold d; exact_mod_cast x.den_pos,da,
    ((l.cp r).of_isCoprime_of_dvd_left yt).mul_right cp,f⟩

def form (b d a y h : ℤ) := b^2*d^2*h+(a*d)^2+(a*d)*y+y^2

theorem Scale.form_eq (s : Scale a b d y k) (j : Join h g c v k w) (r : Reduced a b w) :
    ((form b d a y h:ℤ):ℚ)=b^2*d^2*c := by
  unfold form
  push_cast
  rw [s.eq,←r.eq]
  have e := j.first
  unfold gap at e
  linear_combination -(b:ℚ)^2*d^2*e

theorem Scale.point (s : Scale a b d y k) (j : Join h g c v k w) (r : Reduced a b w) :
    ∃ C : ℤ, (C:ℚ)=d^2*c ∧ b^2*C=form b d a y h ∧ IsCoprime C d := by
  obtain ⟨t,l⟩ := j.lift r
  let M : ℤ := -h*(a^2+t)-g*a*b
  have e : (M:ℚ)=a^2*c := by
    unfold M
    push_cast
    rw [l.eq,←r.eq]
    linear_combination -(b:ℚ)^2*j.cleared
  obtain ⟨i,jj,ec⟩ := (show IsCoprime (a^2) (b^2) from r.cp.pow)
  let C := i*M*d^2+jj*form b d a y h
  have hc : (C:ℚ)=d^2*c := by
    have eq : (i:ℚ)*a^2+jj*b^2=1 := by exact_mod_cast ec
    unfold C
    push_cast
    rw [e,s.form_eq j r]
    linear_combination (d:ℚ)^2*c*eq
  have id : b^2*C=form b d a y h := by
    apply (Int.cast_inj (α:=ℚ)).mp
    rw [Int.cast_mul,Int.cast_pow,hc,s.form_eq j r]
    ring
  have cp : IsCoprime (b^2*C) d := by
    rw [id,show form b d a y h=y^2+d*(b^2*d*h+a^2*d+a*y) by unfold form;ring]
    exact s.cp.of_mul_right_right.pow_left.add_mul_left_left _
  exact ⟨C,hc,id,cp.of_mul_left_right⟩

theorem Join.companion (j : Join h g c v k w)
    {C : ℤ} (hc : (C:ℚ)=d^2*c) :
    ∃ V : ℤ, (V:ℚ)=d^3*v ∧ V^2=4*C^3-(4*h^3+3*g^2)*d^6 := by
  have e : ((d:ℚ)^3*v)^2=((4*C^3-(4*h^3+3*g^2)*d^6:ℤ):ℚ) := by
    push_cast
    rw [hc]
    linear_combination -(d:ℚ)^6*j.equation
  obtain ⟨V,hv⟩ := monic (A:=0) (B:= - (4*C^3-(4*h^3+3*g^2)*d^6))
    (x:=(d:ℚ)^3*v) (by rw [e]; simp)
  refine ⟨V,hv,?_⟩
  rw [←hv] at e
  exact_mod_cast e

#print axioms Lift.scale
#print axioms Scale.point
#print axioms Join.companion

end ThreeCubesResearch.GUFlex
