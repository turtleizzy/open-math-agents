import Dec30VTPrice

/-! Rescale the quartic at three so a level 3w with w a unit can have three unit entries. -/
namespace ThreeCubesResearch.VT

set_option maxHeartbeats 1800000

structure Ramified (w : ℤ) where
  u : ℤ
  t : ℤ
  unit : ¬3∣w
  tune : 9∣u-2*w
  root : 3*t=1+(u*w)^3

namespace Ramified

variable {w : ℤ}

theorem tri (g : ¬3∣w) : IsCoprime 3 w := by
  rcases show w%3=1 ∨ w%3=2 by omega with e|e
  · exact ⟨-(w/3),1,by omega⟩
  exact ⟨w/3+1,-1,by omega⟩

theorem quad (g : ¬3∣w) : 3∣w^2-1 := by
  rcases show w%3=1 ∨ w%3=2 by omega with e|e
  · exact ⟨(w/3)*(w+1),by
      have h : 3*(w/3)=w-1 := by omega
      linear_combination -(w+1)*h⟩
  exact ⟨(w/3+1)*(w-1),by
    have h : 3*(w/3+1)=w+1 := by omega
    linear_combination -(w-1)*h⟩

def select (g : ¬3∣w) (j : ℤ) : Ramified w where
  u := 2*w+9*j
  t := (1+((2*w+9*j)*w)^3)/3
  unit := g
  tune := ⟨j,by ring⟩
  root := by
    obtain ⟨q,h⟩ := quad g
    have e : 3∣1+((2*w+9*j)*w)^3 := by
      let z := 2*w+9*j
      have v : z*w+1=3*(1+2*q+3*j*w) := by unfold z;linear_combination 2*h
      exact ⟨(1+2*q+3*j*w)*((z*w)^2-z*w+1),
        by change 1+(z*w)^3=_
           linear_combination ((z*w)^2-z*w+1)*v⟩
    omega

variable (r : Ramified w)

def a := 16*r.t-5
def b := 43-128*r.t
def c := 11-32*r.t
def s := 4*r.u^3*w^2
def l := 8*r.u^3*w*r.c
def k := 4*r.u^2*w

include r in
theorem wn : w≠0 := by have := r.unit;omega
theorem un : r.u≠0 := by
  intro e
  have h := r.root
  rw [e,zero_mul] at h
  norm_num at h
  omega

theorem values : 3*r.a=1+16*(r.u*w)^3 ∧ 3*r.b=1-128*(r.u*w)^3 ∧
    3*r.c=1-32*(r.u*w)^3 := by
  unfold a b c
  exact ⟨by linear_combination 16*r.root,by linear_combination -128*r.root,
    by linear_combination -32*r.root⟩

def chart : Chart (3*w) where
  a := r.a
  b := r.b
  s := r.s
  l := r.l
  k := r.k
  level := mul_ne_zero (by decide) r.wn
  gap := by unfold a b s;linear_combination 48*r.root
  root := by unfold a b s l c;ring
  scale := by unfold s k a b;ring
  turn := ⟨4*r.u^3*r.c^2,by unfold s l;ring⟩
  mult := ⟨2*r.u*r.c,by unfold k l;ring⟩
  back := ⟨4*r.u*w,by unfold k s;ring⟩
  base := by
    have q : IsCoprime w r.b := ⟨128*r.u^3*w^2,3,by linear_combination r.values.2.1⟩
    have g : 3∣r.t := by
      have h : 3∣r.u*w+1 := by
        obtain ⟨t,v⟩ := r.tune
        obtain ⟨s,i⟩ := quad r.unit
        exact ⟨1+2*s+3*w*t,by linear_combination w*v+2*i⟩
      obtain ⟨m,h⟩ := h
      have z : r.t=3*m-9*m^2+9*m^3 := by
        have v := r.root
        rw [show r.u*w=3*m-1 by omega] at v
        linarith
      exact ⟨m-3*m^2+3*m^3,by omega⟩
    obtain ⟨t,v⟩ := g
    have i : IsCoprime 3 r.b := ⟨128*t-14,1,by unfold b;omega⟩
    exact i.mul_left q
  big := by
    have z : r.b≤ -2 ∨ 2≤r.b := by unfold b;omega
    rcases z with z|z
    · rw [abs_of_nonpos (by omega : r.b≤0)];omega
    rw [abs_of_nonneg (by omega : 0≤r.b)];omega
  large := by
    have h := Int.one_le_abs (mul_ne_zero (pow_ne_zero 2 r.un) r.wn)
    rw [k,mul_assoc,abs_mul,abs_of_pos (by decide : (0:ℤ)<4)]
    omega

theorem multiple : w ∣ r.chart.disc := by
  exact ⟨16*r.u^6*w^3*r.b^2-8*r.u^3*r.a*r.b*r.c,by
    unfold Chart.disc chart s l
    dsimp
    ring⟩

theorem cancellation (x V : ℤ) :
    r.chart.P (r.chart.shift x V) V+r.b^2*V=3*w*(x-3*r.s*r.b*V) := by
  have e : r.a-r.b=4*(3*w)*r.s := r.chart.gap
  unfold Chart.P Chart.shift chart
  dsimp
  linear_combination -r.b*V*e

#print axioms chart
#print axioms cancellation

end Ramified

end ThreeCubesResearch.VT
