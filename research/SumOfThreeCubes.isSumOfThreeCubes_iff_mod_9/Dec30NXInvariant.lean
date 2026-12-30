import Dec30NXExact

/-! The auxiliary cubic equations and quantization of (χ+14nu)/B. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Root

def m (u v r t : ℤ) := -t^2-u*v*r
def k (u v r t : ℤ) := -u*t-r*m u v r t
def ch (n u v r t : ℤ) := n*u+m u v r t*k u v r t

namespace Exact
variable {n B v u w t r : ℤ}

theorem first (h : Exact n B v u w t r) :
    t*m u v r t=u^2*v-n := by
  unfold m
  linear_combination h.level + u*v*h.diff

theorem second (h : Exact n B v u w t r) :
    m u v r t ^3 + n^2=u*v*ch n u v r t := by
  have e : w=u+r*t := by have := h.diff;omega
  rw [h.level,e]
  unfold ch k m
  ring

theorem third (h : Exact n B v u w t r) :
    t^3*ch n u v r t = u^5*v^2-3*n*u^3*v+4*n^2*u-n^2*(B^3*v) := by
  have e : w=u+r*t := by have := h.diff;omega
  rw [h.level,←h.sum,e]
  unfold ch k m
  ring

theorem fourth (h : Exact n B v u w t r) :
    m u v r t ^3 +14*n*t*m u v r t+15*n^2=u*v*(ch n u v r t+14*n*u) := by
  linear_combination h.second + 14*n*h.first

theorem den (h : Exact n B v u w t r) : B ∣ t^3+8*n := by
  obtain ⟨i,hi⟩ := h.dv
  refine ⟨2*B^5*v^3-i*t^2,?_⟩
  linear_combination 8*h.level - t^2*hi - 2*v*(w-u+r*t)*h.diff + 2*v*(u+w+B^3*v)*h.sum


theorem discrete (h : Exact n B v u w t r) :
    B ∣ 16*(ch n u v r t + 14*n*u) := by
  have e : B ∣ 2*u+r*t := ⟨B^2*v,by linear_combination h.sum-h.diff⟩
  have hm : B ∣ 4*m u v r t-5*t^2 := by
    rw [show 4*m u v r t-5*t^2=t*(2*r^2*v-9*t)-2*v*r*(2*u+r*t) by unfold m;ring]
    exact dvd_sub (dvd_mul_of_dvd_right h.dv _) (dvd_mul_of_dvd_right e _)
  have hk : B ∣ 4*k u v r t+3*r*t^2 := by
    rw [show 4*k u v r t+3*r*t^2=(-2*t)*(2*u+r*t)-r*(4*m u v r t-5*t^2) by unfold k;ring]
    exact dvd_sub (dvd_mul_of_dvd_right e _) (dvd_mul_of_dvd_right hm _)
  have q := dvd_add (dvd_sub (dvd_mul_of_dvd_right hk (4*m u v r t))
    (dvd_mul_of_dvd_right hm (3*r*t^2))) (dvd_add (dvd_mul_of_dvd_right h.den (-15*r*t))
      (dvd_mul_of_dvd_right e (120*n)))
  convert q using 1 <;> first | rfl | (unfold ch;ring)

#print axioms discrete
#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
#print axioms den
end Exact
end Root

end ThreeCubesResearch.NX
