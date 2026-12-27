import Dec27Linked

/-! If the nonconstant parts in the linked equations are proportional, the level
is a signed two or there is a nontrivial solution of a pure cubic unit equation. -/
namespace ThreeCubesResearch.Linked
open NormGrid GUMoving EisensteinResidual QuadraticAlgebra

private def beta (s a b c d : ℤ) :=
  d*(a^2+2*s*a*c+3*s^2*c^2)+b*c*(2*a+s*c)
private def gamma (s a b c d : ℤ) :=
  a*d*(2*b+s*d)+c*(b^2+2*s*b*d+3*s^2*d^2)

variable {n s a b c d : ℤ}

private theorem zero_beta (hs : s ≠ 0) (hb : beta s a b c d=0)
    (hg : gamma s a b c d=1) :
    d=0 ∧ c=1 ∧ (b=1 ∨ b= -1) ∧ s= -2*a := by
  unfold beta at hb
  unfold gamma at hg
  have hc : c ∣ 1 := by
    refine ⟨(1+a*d*(2*b+s*d))*(b^2+2*s*b*d+3*s^2*d^2)
      -d*(2*b+s*d)^2*(d*(2*s*a+3*s^2*c)+b*(2*a+s*c)),?_⟩
    linear_combination -(1+a*d*(2*b+s*d))*hg + d*(2*b+s*d)^2*hb
  have hd : a*d-b*c ∣ c := by
    refine ⟨a*d-b*c-(2*a+s*c)*d,?_⟩
    linear_combination -c*hg+d*hb
  have hu := Int.isUnit_iff.mp (isUnit_of_dvd_one (hd.trans hc))
  have hv : (a*d-b*c)^2=1 := by rcases hu with e|e <;> norm_num [e]
  have ha : c=1-3*((a^2+s*a*c+s^2*c^2)*d^2) := by
    linear_combination -c*hg+hv+2*d*hb
  have hm := Int.isUnit_iff.mp (isUnit_of_dvd_one hc)
  have ec : c=1 := by omega
  subst c
  have ha0 : a^2+s*a*1+s^2*1^2 ≠ 0 := by
    nlinarith [sq_nonneg (2*a+s),sq_pos_of_ne_zero hs]
  have he : (a^2+s*a*1+s^2*1^2)*d^2 = 0 := by omega
  have ed : d=0 := by
    have ee := (mul_eq_zero.mp he).resolve_left ha0
    exact sq_eq_zero_iff.mp ee
  subst d
  simp at hu hb
  have eb : b=1 ∨ b= -1 := by omega
  exact ⟨rfl,rfl,eb,by rcases eb with e|e <;> subst b <;> norm_num at hb <;> omega⟩

private theorem coefficients (n s a b c d r t : ℤ) :
    let U := P n s ⟨b,a*r,a*t⟩ ⟨d,c*r,c*t⟩
    let g := gamma s a b c d + 3*n*r*t*c*(a^2+s*a*c+s^2*c^2)
    U.s = g*r+beta s a b c d*n*t^2 ∧ U.t = g*t+beta s a b c d*r^2 := by
  simp only [P,col,NormGrid.mul,R,psi,polar,pair,sc,norm_formula,beta,gamma]
  constructor <;> ring

theorem linear (hs : s ≠ 0) (h : Row (decide (9∣n)) n s ⟨b,a,0⟩ ⟨d,c,0⟩) :
    n=2 ∨ n= -2 := by
  obtain ⟨h1,h2,h3⟩ := h
  obtain ⟨hs1,hs2⟩ := coefficients n s a b c d 1 0
  simp at hs1 hs2
  obtain ⟨rfl,rfl,eb,rfl⟩ := zero_beta hs (hs2.symm.trans h2) (hs1.symm.trans h1)
  have eq : (if 9∣n then b^3-9*a^3*n else -2*b^3)-n=0 := by
    convert h3 using 1
    by_cases e : 9∣n <;>
      simp [bal,pairX,pairY,X,Y,sc,mix,delta,N,e] <;> ring
  split at eq
  · rename_i e
    obtain ⟨k,rfl⟩ := e
    rcases eb with rfl | rfl <;> ring_nf at eq <;> omega
  rcases eb with rfl | rfl <;> norm_num at eq <;> omega


private theorem direction (x y u v : ℤ) (he : x*v=y*u) :
    ∃ a c r t : ℤ, x=a*r ∧ y=a*t ∧ u=c*r ∧ v=c*t := by
  by_cases h : x.gcd y=0
  · obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp h
    exact ⟨0,1,u,v,by simp⟩
  have hg : (x.gcd y:ℤ) ≠ 0 := by exact_mod_cast h
  obtain ⟨r,hr⟩ := Int.gcd_dvd_left x y
  obtain ⟨t,ht⟩ := Int.gcd_dvd_right x y
  refine ⟨x.gcd y,u*x.gcdA y+v*x.gcdB y,r,t,hr,ht,?_,?_⟩
  · apply mul_left_cancel₀ hg
    calc
      _ = x*(u*x.gcdA y+v*x.gcdB y) := by
        rw [Int.gcd_eq_gcd_ab]
        linear_combination -x.gcdB y*he
      _ = _ := by linear_combination (u*x.gcdA y+v*x.gcdB y)*hr
  · apply mul_left_cancel₀ hg
    calc
      _ = y*(u*x.gcdA y+v*x.gcdB y) := by
        rw [Int.gcd_eq_gcd_ab]
        linear_combination x.gcdA y*he
      _ = _ := by linear_combination (u*x.gcdA y+v*x.gcdB y)*ht

private theorem index_unit {n r t g f : ℤ} (h1 : g*r+f*n*t^2=1)
    (h2 : g*t+f*r^2=0) : r^3-n*t^3=1 ∨ r^3-n*t^3= -1 := by
  have he : r^2=(r^3-n*t^3)*g := by
    linear_combination -r^2*h1+n*t^2*h2
  have e : t=(r^3-n*t^3)*(-f) := by
    linear_combination -t*h1+r*h2
  apply Int.isUnit_iff.mp
  apply isUnit_of_dvd_one
  refine ⟨g^3-f*(2*g*r+f*n*t^2)*f*n*t,?_⟩
  linear_combination -(g*r+f*n*t^2+1)*h1+g^2*he+(2*g*r+f*n*t^2)*f*n*t*e

theorem dependent {B C : V} (hs : s ≠ 0)
    (h : Row (decide (9∣n)) n s B C) (hdep : B.s*C.t=B.t*C.s) :
    n=2 ∨ n= -2 ∨ ∃ r t : ℤ, t≠0 ∧ (r^3-n*t^3=1 ∨ r^3-n*t^3= -1) := by
  obtain ⟨b,x,y⟩ := B
  obtain ⟨d,u,v⟩ := C
  change x*v=y*u at hdep
  obtain ⟨a,c,r,t,rfl,rfl,rfl,rfl⟩ := direction x y u v hdep
  by_cases ht : t=0
  · subst t
    simp only [mul_zero] at h
    exact (linear hs h).imp_right Or.inl
  obtain ⟨e1,e2⟩ := coefficients n s a b c d r t
  exact Or.inr (Or.inr ⟨r,t,ht,index_unit (e1.symm.trans h.1) (e2.symm.trans h.2.1)⟩)

#print axioms dependent

#print axioms linear
end ThreeCubesResearch.Linked
