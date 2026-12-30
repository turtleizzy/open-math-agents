import Dec30NXSixCRT

/-! Integral binary forms under unimodular changes and centering of the middle coefficient. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Binary

def value (a b c x y : ℤ) := a*x^2+b*x*y+c*y^2

def Rep (n a b c : ℤ) : Prop :=
  ∃ x y : ℤ, IsCoprime x y ∧ value a b c x y=n

structure Change (a b c A B C s t u v : ℤ) : Prop where
  det : (s*v-t*u)^2=1
  xx : A*s^2+B*s*u+C*u^2=a
  xy : 2*A*s*t+B*(s*v+t*u)+2*C*u*v=b
  yy : A*t^2+B*t*v+C*v^2=c

variable {x y a b c A B C s t u v n : ℤ}

theorem unimodular (h : IsCoprime x y) (d : (s*v-t*u)^2=1) :
    IsCoprime (s*x+t*y) (u*x+v*y) := by
  obtain ⟨p,q,e⟩ := h
  exact ⟨(s*v-t*u)*(p*v-q*u),(s*v-t*u)*(q*s-p*t),by
    linear_combination (s*v-t*u)^2*e+d⟩

theorem Change.map (j : Change a b c A B C s t u v) (x y : ℤ) :
    value A B C (s*x+t*y) (u*x+v*y) = value a b c x y := by
  unfold value
  linear_combination x^2*j.xx+x*y*j.xy+y^2*j.yy

theorem Change.transport (j : Change a b c A B C s t u v) (h : Rep n a b c) : Rep n A B C := by
  obtain ⟨x,y,i,e⟩ := h
  exact ⟨_,_,unimodular i j.det,(j.map x y).trans e⟩

theorem Rep.swap (h : Rep n a b c) : Rep n c b a := by
  obtain ⟨x,y,i,e⟩ := h
  exact ⟨y,x,i.symm,by unfold value at e ⊢;linear_combination e⟩

theorem Rep.flip (h : Rep n a b c) : Rep (-n) (-a) b (-c) := by
  obtain ⟨x,y,i,e⟩ := h
  exact ⟨x,-y,i.neg_right,by unfold value at e ⊢;linear_combination -e⟩

theorem Rep.scale_neg (h : Rep n a b c) : Rep (-n) (-a) (-b) (-c) := by
  obtain ⟨x,y,i,e⟩ := h
  exact ⟨x,y,i,by unfold value at e ⊢;linear_combination -e⟩

theorem Rep.center (h : Rep n a b c) (ha : a≠0) :
    ∃ B C : ℤ, 0≤B ∧ B≤|a| ∧ B^2-4*a*C=b^2-4*a*c ∧ Rep n a B C := by
  obtain ⟨r,e,i,j,k,l⟩ := Six.center b (d:=2*|a|) (by positivity)
  have d : 2*a∣b-e*r := by
    rcases lt_or_gt_of_ne ha with v|v
    · rw [abs_of_neg v,mul_neg,neg_dvd] at l
      exact l
    rwa [abs_of_pos v] at l
  obtain ⟨t,m⟩ := d
  obtain ⟨x,y,p,q⟩ := h
  obtain ⟨f,g,z⟩ := p
  refine ⟨r,a*t^2-b*t+c,i,by omega,?_,e*(x+t*y),y,
    ⟨e*f,g-t*f,?_⟩,?_⟩
  · rw [show b=e*r+2*a*t by omega]
    linear_combination -r^2*k
  · linear_combination z+f*(x+t*y)*k
  unfold value at q ⊢
  linear_combination q+a*(x+t*y)^2*k-y*(x+t*y)*m

#print axioms Change.transport
#print axioms Rep.center
end Toric.Binary

end ThreeCubesResearch.NX
