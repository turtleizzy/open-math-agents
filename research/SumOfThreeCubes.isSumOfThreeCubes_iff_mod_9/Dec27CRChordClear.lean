import Dec27CRChordLine

/-! Necessary clearing factors for both rational points. -/
namespace ThreeCubesResearch.CubicReturn.Chord

def cost (s u : ℤ) := 3*u*s^5*(1-u^6)

namespace Frame
variable {s u h n x y c d m R p q t : ℤ}
variable (g : Frame s u h n x y c d m R)
include g

theorem clears_sum (a : (line n u x y c R).Clears p q t) : q∣t*p*s := by
  obtain ⟨hx,hy,_⟩ := Line.clears.mp a
  rw [g.sum,show t*p*(x+y)=t*p*(x-R*u)+t*p*(y+R*u) by ring]
  exact dvd_add hx hy

theorem first_clear (hm : IsCoprime R m) :
    (line n u x y c R).Clears (R-3*m) R t ↔ R∣3*t := by
  constructor
  · intro a
    let w := t*(R-3*m)
    obtain ⟨i,hi⟩ := g.clears_sum a
    obtain ⟨j,hj⟩ := (Line.clears.mp a).2.2
    change w*s=R*i at hi
    change w*(c-R)=R*j at hj
    have hc : c=1+u*s*h := g.mid
    have hw : w=R*(j+w-u*h*i) := by linear_combination hj-w*hc-u*h*hi
    obtain ⟨a,b,e⟩ := hm
    refine ⟨3*t*a+b*(t-j-w+u*h*i),?_⟩
    have id : 3*t*m=R*(t-j-w+u*h*i) := by
      conv_lhs => rw [show 3*t*m=t*R-w by unfold w; ring]
      linear_combination -hw
    linear_combination b*id-3*t*e
  · rintro ⟨i,hi⟩
    have k : R∣t*(R-3*m) := ⟨t-i*m,by linear_combination -m*hi⟩
    exact Line.clears.mpr ⟨dvd_mul_of_dvd_left k _,dvd_mul_of_dvd_left k _,
      dvd_mul_of_dvd_left k _⟩

theorem eval_minus : h+u∣4*(R-1)-s^3*(1-u^6) := by
  let C := 1-u^2*s
  let D := 2*u-u^3*s
  have ec : c-C=(h+u)*u*s := by rw [g.mid,center]; unfold C; ring
  have ed : d-D= -(h+u)*(1+u*s*(h-u)) := by rw [g.gap_eq,gap,center]; unfold D; ring
  have e : s^3+3*s*D^2+4*C^3=4+s^3*(1-u^6) := by unfold D C; ring
  refine ⟨4*u*s*(c^2+c*C+C^2)-3*s*(1+u*s*(h-u))*(d+D),?_⟩
  linear_combination g.four+e+3*s*(d+D)*ed+4*(c^2+c*C+C^2)*ec

theorem second_clear (a : (line n u x y c R).Clears (n+1) (R-1) t) :
    R-1∣cost s u*t := by
  obtain ⟨i,hi⟩ := g.clears_sum a
  have e : n+1=(R-1)-3*u*s*(h+u) := by
    rw [g.level,g.common,mark,center]
    ring
  have j : 3*u*s^2*t*(h+u)=(R-1)*(t*s-i) := by
    linear_combination -hi+t*s*e
  obtain ⟨r,hr⟩ := g.eval_minus
  refine ⟨12*u*s^2*t-(t*s-i)*r,?_⟩
  unfold cost
  linear_combination -3*u*s^2*t*hr-r*j

theorem coprime (h₀ : IsCoprime (1-u^6) m) : IsCoprime R m := by
  have hs : IsCoprime s m := by
    refine ⟨-u*(u+h),1,?_⟩
    rw [g.common,mark,center]
    ring
  let X := -u^3*s
  let Y := -u^2*s
  have hc : c-Y=m := by rw [g.common,mark,←g.mid]; unfold Y; ring
  have hd : d-X=(u-h)*m := by
    rw [g.common,mark,g.gap_eq,gap,center]
    unfold X
    ring
  let r := 3*s*(u-h)*(d+X)+4*(c^2+c*Y+Y^2)
  have e : 4*R-s^3*(1-u^6)=r*m := by
    have e₀ : s^3+3*s*X^2+4*Y^3=s^3*(1-u^6) := by unfold X Y; ring
    unfold r
    linear_combination g.four+e₀+3*s*(d+X)*hd+4*(c^2+c*Y+Y^2)*hc
  obtain ⟨a,b,eq⟩ := (show IsCoprime (s^3*(1-u^6)) m from hs.pow_left.mul_left h₀)
  exact ⟨4*a,b-a*r,by linear_combination a*e+eq⟩

end Frame

#print axioms Frame.clears_sum
#print axioms Frame.first_clear
#print axioms Frame.eval_minus
#print axioms Frame.second_clear
#print axioms Frame.coprime

end ThreeCubesResearch.CubicReturn.Chord
