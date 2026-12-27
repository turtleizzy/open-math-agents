import Dec26RemRoot
import Dec26RemSeed

/-! Converse under the primitive condition, retaining the coordinates. -/
namespace ThreeCubesResearch.CuspRem
open CuspIndex

variable {N x y z s d F a b c e v k w : ℤ}

theorem good (h : cubicValue s F v k w= -1) : IsCoprime F (6*s) := by
  rw [value_expand] at h
  exact ⟨-4*F*k^3-3*s*(w^2+4*k*v*w-8*k^2*v^2),6*s*v^3*(w-k*v),
    by linear_combination -h⟩

theorem make (hs : x+y=s) (he : 3*N=x^3+y^3+z^3)
    (hF : F=s^3-12*N) (hp : IsCoprime F (2*z)) :
    ∃ a b c e : ℤ, 3*a+s*b=1 ∧ P N a b c s=z ∧
      Q N a b c s+e*F=3*(x-y) ∧ quartic N a b c e s=0 := by
  subst s
  have hd : F+3*(x+y)*(x-y)^2+4*z^3=0 := by
    linear_combination hF-4*he
  obtain ⟨v,k,w,hv,hz,hh⟩ := from_coprime hp hd
  obtain ⟨a,b,c,e,ha,hp',hq⟩ := correction hF (good hv) hz hh
  refine ⟨a,b,c,e,ha,hp',hq,?_⟩
  have hn : F≠0 := by
    obtain ⟨A,B,h⟩ := hp
    intro h0
    rw [h0] at h
    have h2 : (2:ℤ) ∣ 1 := ⟨B*z,by linear_combination -h⟩
    norm_num at h2
  have h := quartic_eq N a b c e (x+y)
  rw [←hF,hp',hq] at h
  apply mul_left_cancel₀ hn
  linear_combination 3*hd-h

theorem from_root (h : quartic N a b c e s=0) (hF : F=s^3-12*N)
    (hc : IsCoprime F 6) :
    ∃ x y z : ℤ, x+y=s ∧ 3*N=x^3+y^3+z^3 ∧ IsCoprime F (2*z) := by
  obtain ⟨x,hx,hq⟩ := outputs h
  let z := P N a b c s
  let d := 2*x-s
  let m := 6*a+b*s+c*s^2
  have he : F+3*s*d^2+4*z^3=0 := by
    unfold d z
    linear_combination hF-4*hx
  have hq' : Q N a b c s+e*F=3*d := by rw [hF]; exact hq
  have h2 : IsCoprime F 2 := (show IsCoprime F (2*3) by simpa using hc).of_mul_right_left
  have h12 : IsCoprime F 12 := by simpa using h2.mul_right hc
  have h36 : IsCoprime F 36 := by simpa using hc.pow_right (n:=2)
  obtain ⟨i,j,hh⟩ := hc
  let v := j*m
  have hv : m=6*v+F*(i*m) := by unfold v; linear_combination -m*hh
  have hZ : F∣z+3*s*v^2 := by
    apply h12.dvd_of_dvd_mul_left
    obtain ⟨l,hl⟩ := second_rem (12*N) (6*a) b c s
    rw [←hF,second_scale] at hl
    change s*m^2- -12*z=F*l at hl
    exact ⟨l-s*(m+6*v)*(i*m),by linear_combination hl-s*(m+6*v)*hv⟩
  obtain ⟨k,hk⟩ := hZ
  have hD : F∣-(d+2*v*z) := by
    apply h36.dvd_of_dvd_mul_left
    obtain ⟨l,hl⟩ := third_rem (12*N) (6*a) b c s
    rw [←hF,third_scale] at hl
    change s*m^3-12*Q N a b c s=F*l at hl
    refine ⟨l-12*e-s*(m^2+m*(6*v)+(6*v)^2)*(i*m)-72*v*k,?_⟩
    linear_combination hl+12*hq'-s*(m^2+m*(6*v)+(6*v)^2)*hv-72*v*hk
  obtain ⟨w,hw⟩ := hD
  have hz : z=F*k-3*s*v^2 := by linear_combination hk
  have hd : d= -F*w-2*v*z := by linear_combination -hw
  have hn : F≠0 := by
    intro h0
    rw [h0] at hh
    have h6 : (6:ℤ) ∣ 1 := ⟨j,by linear_combination -hh⟩
    norm_num at h6
  have hu : cubicValue s F v k w= -1 := by
    apply mul_left_cancel₀ hn
    rw [multiply_value hz hd]
    linear_combination he
  exact ⟨x,s-x,z,by ring,hx,by rw [hz]; exact value_coprime hu⟩

theorem primitive_iff (N s : ℤ) (hc : IsCoprime (s^3-12*N) 6) :
    (∃ a b c e : ℤ, quartic N a b c e s=0) ↔
      ∃ x y z : ℤ, x+y=s ∧ 3*N=x^3+y^3+z^3 ∧ IsCoprime (s^3-12*N) (2*z) := by
  constructor
  · rintro ⟨a,b,c,e,h⟩
    exact from_root h rfl hc
  rintro ⟨x,y,z,ha,hb,hp⟩
  obtain ⟨a,b,c,e,_,_,_,h⟩ := make ha hb rfl hp
  exact ⟨a,b,c,e,h⟩

#print axioms make
#print axioms from_root
#print axioms primitive_iff

end ThreeCubesResearch.CuspRem
