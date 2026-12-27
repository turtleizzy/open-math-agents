import Dec26GUSquareFixed

/-! Recover integral sign factors from every integral square-index input. -/
namespace ThreeCubesResearch.GUSquare
variable {s F u v w x t d f g p q a b n : ℤ}

theorem cop_part {m n r h X D : ℤ} (e : (m-n)*X+r*D=1)
    (hm : h∣m) (hr : h∣r) : IsCoprime h n := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := hr
  exact ⟨a*X+b*D,-X,by linear_combination e-X*ha-D*hb⟩

theorem parts (e : 2*t*x+3*s*w*d=1) (sq : t^2+3*s*x*w^2=u^2) :
    ∃ f g p q : ℤ, f*g=3*s ∧ p*q=w ∧ IsCoprime (f*p) (g*q) ∧
      f*p^2∣t+u ∧ g*q^2∣u-t := by
  have eq : (t+u)*(u-t)=3*s*w^2*x := by linear_combination -sq
  have h₁ : 3*s∣(t+u)*(u-t) := ⟨w^2*x,by linear_combination eq⟩
  have h₂ : w∣(t+u)*(u-t) := ⟨3*s*w*x,by linear_combination eq⟩
  obtain ⟨f,g,hf,hg,ef⟩ := exists_dvd_and_dvd_of_dvd_mul h₁
  obtain ⟨p,q,hp,hq,ep⟩ := exists_dvd_and_dvd_of_dvd_mul h₂
  have ev : (t+u-(u-t))*x+3*s*w*d=1 := by linear_combination e
  have ew : (u-t-(t+u))*(-x)+3*s*w*d=1 := by linear_combination e
  have r₁ : f∣3*s*w := ⟨g*w,by rw [ef];ring⟩
  have r₂ : g∣3*s*w := ⟨f*w,by rw [ef];ring⟩
  have r₃ : p∣3*s*w := ⟨3*s*q,by rw [ep];ring⟩
  have r₄ : q∣3*s*w := ⟨3*s*p,by rw [ep];ring⟩
  have cf := cop_part ev hf r₁
  have cg := cop_part ew hg r₂
  have cp := cop_part ev hp r₃
  have cq := cop_part ew hq r₄
  have cr : IsCoprime (f*p) (g*q) := by
    have c := cf.mul_left cp
    exact (c.of_isCoprime_of_dvd_right hg).mul_right (c.of_isCoprime_of_dvd_right hq)
  refine ⟨f,g,p,q,ef.symm,ep.symm,cr,?_,?_⟩
  · apply (cf.mul_left cp.pow_left).dvd_of_dvd_mul_right
    exact ⟨g*q^2*x,by rw [eq,ef,ep];ring⟩
  apply (cg.mul_left cq.pow_left).dvd_of_dvd_mul_left
  exact ⟨f*p^2*x,by rw [eq,ef,ep];ring⟩

theorem build (e : 2*t*x+3*s*(p*q)*d=1) (sq : t^2+3*s*x*(p*q)^2=u^2)
    (eq : f*g=3*s) (cp : IsCoprime (f*p) (g*q)) (nu : u≠0) (ne : s*(p*q)≠0)
    (ha : t+u=f*p^2*a) (hb : u-t=g*q^2*b) :
    ∃ j l : ℤ, Split f g p q u j l a b ∧ x=a*b ∧ t=f*p^2*a-u := by
  have hp := right_ne_zero_of_mul ne
  have xab : x=a*b := by
    apply mul_left_cancel₀ (show 3*s*(p*q)^2≠0 by
      have := left_ne_zero_of_mul ne
      positivity)
    have e₁ : (t+u)*(u-t)=(f*p^2*a)*(g*q^2*b) := by rw [ha,hb]
    linear_combination sq+e₁+(p*q)^2*a*b*eq
  have ht : t=f*p^2*a-u := by linear_combination ha
  have su : f*p^2*a+g*q^2*b=2*u := by linear_combination -ha-hb
  rw [xab,ht,←eq] at e
  let j := g*q*d*(g*q^2)+6*u*p*a^2-2*f*p^3*a^3
  let l := -(f*p*d*(f*p^2))+6*u*q*b^2-2*g*q^3*b^3
  have ej : 4*u^2*a=f*p*j-g*q^2 := by
    unfold j
    linear_combination 2*(f*p^2*a-u)*a*su-g*q^2*e
  have el : 4*u^2*b=f*p^2+g*q*l := by
    unfold l
    linear_combination -2*b*(f*p^2*a-g*q^2*b+u)*su+f*p^2*e
  exact ⟨j,l,⟨cp,nu,by linear_combination 4*u^2*su-f*p^2*ej-g*q^2*el,ej,el⟩,xab,ht⟩

theorem converse (h : value s F u v w=1) :
    ∃ f g p q j l a b : ℤ, f*g=3*s ∧ p*q=w ∧ Split f g p q u j l a b ∧
      P s F u v=a*b ∧ 8*u^2*v=j*l+w ∧
      64*u^6*F=3*s*((j*l)^2+6*w*(j*l)-3*w^2)+4*(f^2*p^3*j-g^2*q^3*l) := by
  have hu : u≠0 := by
    intro e
    rw [e,quadratic] at h
    unfold B C at h
    have c : (3:ℤ)∣1 :=
      ⟨w^2*s*F+12*v^3*w*s^2,by linear_combination -h⟩
    norm_num at c
  have e := (determinant s F u v w).trans h
  have sq := square s F u v w
  rw [h,mul_one] at sq
  have ne : s*w≠0 := by
    intro hz
    have c : (2:ℤ)∣1 := ⟨T s F u v w*P s F u v,by
      linear_combination -e+3*D s F u v w*hz⟩
    norm_num at c
  obtain ⟨f,g,p,q,ef,ep,cp,⟨a,ha⟩,⟨b,hb⟩⟩ := parts e sq
  subst w
  obtain ⟨j,l,c,hp,ht⟩ := build e sq ef cp hu ne ha hb
  exact ⟨f,g,p,q,j,l,a,b,ef,rfl,c,hp,c.index ef ne hp ht,c.level ef ne hp ht⟩

#print axioms converse
end ThreeCubesResearch.GUSquare
