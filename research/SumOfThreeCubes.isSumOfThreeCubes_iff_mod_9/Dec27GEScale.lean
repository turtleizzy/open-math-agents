import Dec27GEWeighted
import Mathlib.Data.ZMod.Basic

/-!
A trace with a prescribed large square factor and a two-sign test on it.
-/

namespace ThreeCubesResearch.Dec27GE.Scale

theorem construct {r b i n : ℤ} (e : 4*n=r^3+4*b^3+3*r*i^2)
    (odd : (i-r)%2=0) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨x,hx⟩ : (2:ℤ)∣r+i := by omega
  obtain ⟨y,hy⟩ : (2:ℤ)∣r-i := by omega
  refine ⟨x,y,b,?_⟩
  rw [show r=x+y by omega,show i=x-y by omega] at e
  linarith

theorem transfer {r t a b i n : ℤ} (h : 4*(a^3+b^3)=r^3*(t^6-1))
    (e : 4*n=r^3*t^6-4*a^3+3*r*i^2) (odd : (i-r)%2=0) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n :=
  construct (b:=b) (by linear_combination e-h) odd

theorem opposite {n z r u i : ℤ} (e : n=z^3+3*r*u)
    (h : i^2=(2*z-r)^2+4*u) :
    ∃ x y w : ℤ, x^3+y^3+w^3=n := by
  have par : (2:ℤ)∣(i-r)^2 := by
    refine ⟨2*z^2-2*z*r+r^2+2*u-i*r,?_⟩
    linear_combination h
  apply construct (r:=r) (b:=z-r) (i:=i) (n:=n)
  · linear_combination 4*e-3*r*h
  · have := Int.prime_two.dvd_of_dvd_pow (n:=2) par
    omega

theorem lift {n z r c : ℤ} (e : n=z^3+3*r*c^2)
    (h : ∃ i : ℤ, i^2=(2*z-r)^2+4*c^2 ∨ i^2=(2*z+r)^2-4*c^2) :
    ∃ x y w : ℤ, x^3+y^3+w^3=n := by
  obtain ⟨i,h|h⟩ := h
  · exact opposite (r:=r) (z:=z) (u:=c^2) (i:=i) (by linear_combination e) h
  · exact opposite (r:= -r) (u:= -(c^2)) (i:=i) (z:=z)
      (by linear_combination e) (by linear_combination h)

def P (u : ℤ) := 27*u^2-10*u+1

def K (v : ℤ) := 135*(1728*v)-23

def G (v : ℤ) := 12+K v*P (1728*v)

def J (v : ℤ) := v*K v*(432+K v*P (1728*v)*(36+K v*P (1728*v)))

def S (v : ℤ) := 116640*v+1+(54*(1728*v)-10)*v*(K v)^2*
    (36+K v*P (1728*v))+27*(J v)^2

theorem first (n j : ℤ) :
    n-(n*j*(4-27*(n^2*j^3)))^3=n*(27*(n^2*j^3)-1)^2*P (n^2*j^3) := by
  unfold P
  ring

theorem second (v : ℤ) : P (v*(G v)^3)=(P (1728*v))^2*S v := by
  have hg : v*(G v)^3=1728*v+P (1728*v)*J v := by
    unfold G J
    ring
  have h (t i : ℤ) : P (t+P t*i)=P t*(1+(54*t-10)*i+27*P t*i^2) := by
    unfold P
    ring
  have h' : 1+(54*(1728*v)-10)*(v*K v*432)=(116640*v+1)*P (1728*v) := by
    unfold K P
    ring
  have j : J v=v*K v*432+v*(K v)^2*P (1728*v)*(36+K v*P (1728*v)) := by
    unfold J
    ring
  rw [hg,h]
  unfold S
  linear_combination P (1728*v)*h'+P (1728*v)*(54*(1728*v)-10)*j

theorem divisible (a n : ℤ) : (3:ℤ) ∣ n*S ((3*a+1)^3*n^2) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  unfold S K P
  push_cast
  have hc : ∀ x : ZMod 3, x^3=x := by decide
  simp only [show (1728:ZMod 3)=0 by decide,show (3:ZMod 3)=0 by decide,
    show (27:ZMod 3)=0 by decide,show (23:ZMod 3)= -1 by decide,
    show (116640:ZMod 3)=0 by decide,show (10:ZMod 3)=1 by decide,
    show (36:ZMod 3)=0 by decide]
  calc
    _ = (n:ZMod 3)-(n:ZMod 3)^3 := by ring
    _ = 0 := by rw [hc,sub_self]

theorem row {n m v j w r : ℤ} (hv : v=m^3*n^2) (hj : j=m*G v)
    (hw : w=n^2*j^3) (hr : n*S v=3*r) :
    n=(n*j*(4-27*w))^3+3*r*((27*w-1)*P (1728*v))^2 := by
  have hw' : w=v*(G v)^3 := by rw [hw,hj];linear_combination -(G v)^3*hv
  have e := first n j
  rw [← hw,show P w=(P (1728*v))^2*S v by rw [hw',second]] at e
  linear_combination e+((27*w-1)*P (1728*v))^2*hr

end ThreeCubesResearch.Dec27GE.Scale
