import Dec30CBSharp

/-! Integer coordinates for the toric pencil after removing the direction norm from the denominator. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2100000

variable {n a b c d u v g x y z : ℤ}

variable {s k : ℤ}

structure Chart (a b d s k u v x y z : ℤ) : Prop where
  dir : IsCoprime u v
  nz : s≠0
  diff : a-b=k*H u v
  left : s*x=a-k*v^2
  right : s*y=b+k*u^2
  last : s*z=d

theorem Hit.chart (p : Row n a b c d) (w : Hit n a b d u v g) (hn : n≠0) :
    ∃ x y z s k : ℤ, x^3+y^3+z^3=n ∧ n*g=H u v*s ∧
      Chart (n*a) (n*b) (n*d) s k u v x y z := by
  obtain ⟨x,y,z,e,hx,hy,hz⟩ := w.solve p
  obtain ⟨s,hs⟩ := w.scale p
  obtain ⟨k,hk⟩ := w.sharp p
  have he := (hpos w.dir).ne'
  refine ⟨x,y,z,s,k,e,hs,w.dir,?_,by linear_combination hk,?_,?_,?_⟩
  · intro t
    rw [t,mul_zero] at hs
    exact mul_ne_zero hn w.nz hs
  · apply mul_left_cancel₀ he
    unfold A at hx
    linear_combination -n*hx-x*hs-v^2*hk
  · apply mul_left_cancel₀ he
    unfold B at hy
    linear_combination -n*hy-y*hs+u^2*hk
  apply mul_left_cancel₀ he
  linear_combination -n*hz-z*hs

theorem Chart.relations (t : Chart a b d s k u v x y z) :
    s*(x-y)=k*u*v ∧ (a-s*x)*(s*y-b)=(s*x-s*y)^2 ∧
      s*(a*y+b*x)=s^2*(x^2-x*y+y^2)+a*b := by
  have r : s*(x-y)=k*u*v := by
    have h := t.diff
    unfold H at h
    linear_combination t.left-t.right+h
  have e : (a-s*x)*(s*y-b)=(s*x-s*y)^2 := by
    rw [← mul_sub,r,t.left,t.right]
    ring
  exact ⟨r,e,by linear_combination e⟩

theorem Chart.j (t : Chart a b d s k u v x y z) :
    J a b u v = s*H u v*(u*x-v*y) := by
  unfold J
  have h := t.diff
  unfold H at h ⊢
  linear_combination -(u^2+u*v+v^2)*u*t.left+(u^2+u*v+v^2)*v*t.right-
    (u+v)*u*v*h

theorem Hit.j (w : Hit n a b d u v g) : g ∣ J a b u v := by
  rw [show J a b u v=u*A a b u v-v*B a b u v by unfold J A B H;ring]
  exact dvd_sub (dvd_mul_of_dvd_right w.da _) (dvd_mul_of_dvd_right w.db _)

theorem Chart.linear (t : Chart a b d s k u v x y z) :
    s^2*x*y-a*b=k*(u+v)*s*(u*x-v*y) := by
  have r := t.relations.1
  have i : a=s*x+k*v^2 := by linear_combination -t.left
  have j : b=s*y-k*u^2 := by linear_combination -t.right
  rw [i,j]
  linear_combination -k*u*v*r

#print axioms Hit.chart
#print axioms Chart.relations
#print axioms Chart.j
#print axioms Hit.j
#print axioms Chart.linear

end ThreeCubesResearch.Bridge
