import Dec30VTRootLattice

/-! Three elementary divisions in the real quadratic order. -/
namespace ThreeCubesResearch.VT.RootThree

set_option maxHeartbeats 2200000

def X (u v : ℤ) := u^3+9*u*v^2
def Y (u v : ℤ) := 3*u^2*v+3*v^3

variable {q t u v x y n : ℤ}

theorem divide (z : q≠0) (e : q∣t^2-3) (p : q∣u-t*v) (h : u^2-3*v^2=q)
    (l : x^2-3*y^2=q*n) (i : IsCoprime (x+t*y) q) :
    ∃ a b : ℤ, x=a*u+3*b*v ∧ y=b*u+a*v ∧ a^2-3*b^2=n ∧ IsCoprime (a+t*b) q := by
  have g : q∣(x-t*y)*(x+t*y) := by
    rw [show (x-t*y)*(x+t*y)=(x^2-3*y^2)-(t^2-3)*y^2 by ring,l]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left e _)
  have r : q∣x-t*y := i.symm.dvd_of_dvd_mul_right g
  have d : q∣x*u-3*y*v := by
    rw [show x*u-3*y*v=x*(u-t*v)+(x-t*y)*t*v+(t^2-3)*y*v by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right p _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left r _) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _)
  have f : q∣y*u-x*v := by
    rw [show y*u-x*v=y*(u-t*v)-(x-t*y)*v by ring]
    exact dvd_sub (dvd_mul_of_dvd_right p _) (dvd_mul_of_dvd_left r _)
  obtain ⟨a,j⟩ := d
  obtain ⟨b,k⟩ := f
  have w : x=a*u+3*b*v := by
    apply mul_left_cancel₀ z
    linear_combination u*j+3*v*k-x*h
  have m : y=b*u+a*v := by
    apply mul_left_cancel₀ z
    linear_combination u*k+v*j-y*h
  refine ⟨a,b,w,m,?_,?_⟩
  · apply mul_left_cancel₀ z
    rw [w,m] at l
    linear_combination l-(a^2-3*b^2)*h
  have c : IsCoprime ((a+t*b)*(u+t*v)) q := by
    obtain ⟨s,hs⟩ := e
    rw [show (a+t*b)*(u+t*v)=x+t*y+(s*b*v)*q by
      rw [w,m];linear_combination b*v*hs]
    exact i.add_mul_right_left _
  exact c.of_mul_left_left

theorem decomposition (p : q≤ -2) (r : q%3=1)
    (h : (1-y)^2-3*y^2=q^3) :
    ∃ a b u v : ℤ, a^2-3*b^2=1 ∧ u^2-3*v^2=q ∧
      1-y=a*X u v+3*b*Y u v ∧ y=b*X u v+a*Y u v := by
  let t := 1+2*y
  have e : q∣t^2-3 := ⟨-2*q^2,by unfold t;linear_combination -2*h⟩
  have i : IsCoprime (1-y+t*y) q := by
    have l : (y+2)*(1-y+t*y)+(y+1)*q^3=3 := by
      unfold t
      linear_combination -(y+1)*h
    have f : q-3*(q/3)=1 := by omega
    exact ⟨-(q/3)*(y+2),1-(q/3)*(y+1)*q^2,
      by linear_combination -(q/3)*l + f⟩
  obtain ⟨u,v,j,k⟩ := generator p r e
  have z : q≠0 := by omega
  obtain ⟨a₁,b₁,w₁,m₁,s₁,z₁⟩ := divide z e j k (n:=q^2) (by rw [h];ring) i
  obtain ⟨a₂,b₂,w₂,m₂,s₂,z₂⟩ := divide z e j k (n:=q) (by rw [s₁];ring) z₁
  obtain ⟨a,b,w,m,s,_⟩ := divide z e j k (n:=1) (by rw [s₂];ring) z₂
  exact ⟨a,b,u,v,s,k,
    by rw [w₁,w₂,m₂,w,m];unfold X Y;ring,
    by rw [m₁,w₂,m₂,w,m];unfold X Y;ring⟩

#print axioms divide
#print axioms decomposition

end ThreeCubesResearch.VT.RootThree
