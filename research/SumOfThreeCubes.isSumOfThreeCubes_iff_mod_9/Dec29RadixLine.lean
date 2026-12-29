import Dec29RadixSupport

/-! The same rational multiple root in every completion, including a drop of degree. -/
namespace ThreeCubesResearch.Radix

variable {K : Type} [Field K] [CharZero K]

def root (f g h k : ℤ) : ℚ :=
  if f*h=g^2 then -(g:ℚ)/f else ((g:ℚ)*h-f*k)/(2*(f*h-g^2))

theorem at_root (t : K) (f g h k : ℤ) (hk : k≠0)
    (eq : (f:K)*t^3+3*g*t^2+3*h*t+k=0)
    (der : (f:K)*t^2+2*g*t+h=0) : (root f g h k:K)=t := by
  have m : (g:K)*t^2+2*h*t+k=0 := by linear_combination eq - t*der
  unfold root
  split
  next e =>
    have hf : (f:K) ≠ 0 := by
      by_contra ef
      have fz : f=0 := by exact_mod_cast ef
      have gz : g=0 := sq_eq_zero_iff.mp (by rw [← e,fz,zero_mul])
      have hz : (h:K)=0 := by simpa [gz,fz] using der
      have kn : (k:K)≠0 := by exact_mod_cast hk
      exact kn (by simpa [hz,gz] using m)
    have e' : (f:K)*h=g^2 := by exact_mod_cast e
    have hz : ((f:K)*t+g)^2=0 := by linear_combination (f:K)*der - e'
    push_cast
    rw [div_eq_iff hf]
    linear_combination -sq_eq_zero_iff.mp hz
  next e =>
    have ne : (f:K)*h-g^2≠0 := sub_ne_zero.mpr (by exact_mod_cast e)
    push_cast
    rw [div_eq_iff (mul_ne_zero (by norm_num) ne)]
    linear_combination (g:K)*der - (f:K)*m

def along (U V W a b c n : ℤ) : ℚ :=
  U + (a:ℚ) * root (a^3+b^3+c^3) (a^2*U+b^2*V+c^2*W) (a*U^2+b*V^2+c*W^2)
    (U^3+V^3+W^3-n)

theorem line_coordinate {n U V W a b c : ℤ} {X Y Z t : K}
    (hn : ¬ XS.Represented n)
    (ex : X=U+a*t) (ey : Y=V+b*t) (ez : Z=W+c*t)
    (ev : a*X^2+b*Y^2+c*Z^2=0) (h : X^3+Y^3+Z^3=n) :
    (along U V W a b c n:K)=X := by
  have hk : U^3+V^3+W^3-n≠0 := fun e => hn ⟨U,V,W,sub_eq_zero.mp e⟩
  have he := at_root t (a^3+b^3+c^3) (a^2*U+b^2*V+c^2*W) (a*U^2+b*V^2+c*W^2)
    _ hk
  rw [ex,ey,ez] at h ev
  unfold along
  rw [Rat.cast_add,Rat.cast_intCast,Rat.cast_mul,Rat.cast_intCast,he _ _,ex]
  · push_cast
    linear_combination h
  · push_cast
    linear_combination ev

#print axioms at_root
#print axioms line_coordinate

end ThreeCubesResearch.Radix
