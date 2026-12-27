import Dec26RemForms

/-! An integral isotropic direction realizes the prescribed third coordinate
without changing the residue of the difference. -/
namespace ThreeCubesResearch.CuspRem

variable {N s F v k z w d : ℤ}

theorem factors (hc : IsCoprime F (6*s)) :
    IsCoprime F 4 ∧ IsCoprime F 12 ∧ IsCoprime F s := by
  have h := hc.of_mul_right_left
  have h2 := (show IsCoprime F (2*3) by simpa using h).of_mul_right_left
  exact ⟨by simpa using h2.pow_right (n:=2),
    by simpa using h2.mul_right h,hc.of_mul_right_right⟩

theorem unit_s (hF : F=s^3-12*N) (hc : IsCoprime F (6*s)) : ¬3∣s := by
  rintro ⟨m,rfl⟩
  exact Int.prime_three.not_isUnit (hc.isUnit_of_dvd'
    ⟨9*m^3-4*N,by rw [hF]; ring⟩ ⟨6*m,by ring⟩)

theorem seed (hF : F=s^3-12*N) (hc : IsCoprime F (6*s))
    (hz : z=F*k-3*s*v^2) :
    ∃ a b c g : ℤ, 3*a+s*b=1 ∧ P N a b c s=z ∧ 6*a+b*s+c*s^2=6*v+F*g := by
  have hs := unit_s hF hc
  obtain ⟨h4,_,i,j,he⟩ := factors hc
  let t := j*(2-6*v)
  let g := i*(2-6*v)
  have ht : 2-s*t=6*v+F*g := by
    unfold g t
    linear_combination -(2-6*v)*he
  have h : F∣3*z-s^2*t+3*N*t^2+s := by
    apply h4.dvd_of_dvd_mul_left
    refine ⟨12*k+s*g*(2-s*t+6*v)-t^2,?_⟩
    linear_combination 12*hz+s*(2-s*t+6*v)*ht+t^2*hF
  obtain ⟨c,hh⟩ := h
  let b := t+s*c
  have h3 : 3∣1-s*b := by
    apply (Int.prime_three.coprime_iff_not_dvd.mpr hs).dvd_of_dvd_mul_left
    refine ⟨-(z+N*t^2+4*N*c),?_⟩
    unfold b
    linear_combination hh+c*hF
  obtain ⟨a,ha⟩ := h3
  have hV : 6*a+b*s+c*s^2=6*v+F*g := by
    unfold b at ha ⊢
    linear_combination ht-2*ha
  refine ⟨a,b,c,g,by linear_combination -ha,?_,hV⟩
  apply mul_left_cancel₀ (by decide : (-12:ℤ)≠0)
  rw [←second_scale,show 6*a=2-2*s*b by linear_combination -2*ha]
  unfold b second
  linear_combination 4*hh+4*c*hF

theorem correction (hF : F=s^3-12*N) (hc : IsCoprime F (6*s))
    (hz : z=F*k-3*s*v^2) (hd : d= -F*w-2*v*z) :
    ∃ a b c e : ℤ, 3*a+s*b=1 ∧ P N a b c s=z ∧ Q N a b c s+e*F=3*d := by
  obtain ⟨a,b,c,g,ha,hp,hv⟩ := seed hF hc hz
  have ht : F ∣ 3*d-Q N a b c s := by
    apply (factors hc).2.1.dvd_of_dvd_mul_left
    rw [mul_sub,←third_scale]
    obtain ⟨l,hl⟩ := third_rem (12*N) (6*a) b c s
    rw [←hF,hv] at hl
    refine ⟨l-36*w-72*v*k-s*g*((6*v+F*g)^2+(6*v+F*g)*(6*v)+(6*v)^2),?_⟩
    linear_combination 36*hd+hl-72*v*hz
  obtain ⟨e,he⟩ := ht
  exact ⟨a,b,c,e,ha,hp,by linear_combination -he⟩

#print axioms seed
#print axioms correction

end ThreeCubesResearch.CuspRem
