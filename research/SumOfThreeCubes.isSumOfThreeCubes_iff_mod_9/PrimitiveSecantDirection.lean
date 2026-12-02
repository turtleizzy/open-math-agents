module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The content of a split integral quadratic exactly determines the product
of the reduced denominators of its two roots, including the two parameters
of a secant through a point of denominator two. -/

namespace ThreeCubesResearch.PrimitiveSecantDirection

@[expose] public def content (a b c : ℤ) : ℕ := a.natAbs.gcd (b.natAbs.gcd c.natAbs)

private theorem primitive {r e s v : ℤ} (h : IsCoprime e r) (h' : IsCoprime v s) :
    content (e*v) (e*s+r*v) (r*s)=1 := by
  let d:=content (e*v) (e*s+r*v) (r*s)
  have lift {a : ℤ} (ha : d∣a.natAbs) : (d:ℤ)∣a :=
    Int.natAbs_dvd_natAbs.mp (by simpa using ha)
  have h0 : (d:ℤ)∣e*v := lift (Nat.gcd_dvd_left _ _)
  have h1 : (d:ℤ)∣e*s+r*v := lift ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have h2 : (d:ℤ)∣r*s := lift ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  obtain ⟨x,y,hxy⟩ := h
  obtain ⟨z,w,hzw⟩ := h'
  let m:=x*w-y*z
  let t:=m*e*s
  let a:=x*z*(e*v)+y*z*(e*s+r*v)+y*w*(r*s)
  have ha : (d:ℤ)∣a := dvd_add (dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _))
    (dvd_mul_of_dvd_right h2 _)
  have eone : a+t=1 := by
    dsimp [a,t,m]
    linear_combination (z*v+w*s)*hxy+hzw
  have ht : t^2=m^2*((e*s+r*v)*(e*s)-(e*v)*(r*s)) := by dsimp [t]; ring
  have ht2 : (d:ℤ)∣t^2 := ht ▸ dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left h1 _)
    (dvd_mul_of_dvd_left h0 _)) _
  have key : a*(1+t)+t^2=1 := by linear_combination (1+t)*eone
  have dd : (d:ℤ)∣(1:ℤ) := key ▸ dvd_add (dvd_mul_of_dvd_left ha _) ht2
  exact Nat.dvd_one.mp (Int.ofNat_dvd.mp dd)

private theorem split {a b c r e s v : ℤ} (he : e≠0) (hv : v≠0)
    (hr : IsCoprime e r) (hs : IsCoprime v s) (hne : e*s-r*v≠0)
    (h1 : a*r^2+b*r*e+c*e^2=0) (h2 : a*s^2+b*s*v+c*v^2=0) :
    ∃ k : ℤ, a=k*(e*v) ∧ b= -(k*(e*s+r*v)) ∧ c=k*(r*s) := by
  have da : e∣a*r*r := ⟨-b*r-c*e,by linear_combination h1⟩
  obtain ⟨l,hl⟩ := hr.dvd_of_dvd_mul_right (hr.dvd_of_dvd_mul_right da)
  have first : (b+r*l)*r+c*e=0 := by
    apply mul_left_cancel₀ he; rw [hl] at h1; linear_combination h1
  obtain ⟨u,hu⟩ := hr.dvd_of_dvd_mul_right (show e∣(b+r*l)*r from ⟨-c,by linear_combination first⟩)
  have hc : c= -r*u := by
    apply mul_left_cancel₀ he; rw [hu] at first; linear_combination first
  have second : (e*s-r*v)*(l*s+u*v)=0 := by
    rw [hl,hc] at h2
    linear_combination h2-s*v*hu
  have ez := (mul_eq_zero.mp second).resolve_left hne
  obtain ⟨k,hk⟩ := hs.dvd_of_dvd_mul_right (show v∣l*s from ⟨-u,by linear_combination ez⟩)
  have eu : u= -k*s := by
    apply mul_left_cancel₀ hv
    rw [hk] at ez
    linear_combination ez
  refine ⟨k,?_,?_,?_⟩
  · rw [hl,hk]; ring
  · rw [hk,eu] at hu; linear_combination hu
  · rw [hc,eu]; ring

public theorem denominator_product {a b c r e s v : ℤ} (he : e≠0) (hv : v≠0)
    (hr : IsCoprime e r) (hs : IsCoprime v s) (hne : e*s-r*v≠0)
    (h1 : a*r^2+b*r*e+c*e^2=0) (h2 : a*s^2+b*s*v+c*v^2=0) :
    a.natAbs=content a b c * (e*v).natAbs := by
  obtain ⟨k,hA,hB,hC⟩ := split he hv hr hs hne h1 h2
  have hp := primitive hr hs
  rw [hA,hB,hC]
  unfold content at hp ⊢
  simp only [Int.natAbs_mul,Int.natAbs_neg,Nat.gcd_mul_left,Int.natAbs_mul] at hp ⊢
  rw [hp,Nat.mul_one]

@[expose] public def total (h : Fin 3 → ℤ) : ℤ := h 0^3+h 1^3+h 2^3

@[expose] public def polar (a b : Fin 3 → ℤ) : ℤ := a 0^2*b 0+a 1^2*b 1+a 2^2*b 2

public theorem direction_equation {n t e : ℤ} {P Q h : Fin 3 → ℤ} (ht : t≠0)
    (hp : total P=n*2^3) (hq : total Q=n*e^3) (hd : ∀ j, e*P j+t*h j=2*Q j) :
    total h*t^2+3*polar h P*t*e+3*polar P h*e^2=0 := by
  have calcCube : (e*P 0+t*h 0)^3+(e*P 1+t*h 1)^3+(e*P 2+t*h 2)^3=8*n*e^3 := by
    rw [hd,hd,hd]; unfold total at hq; linear_combination 8*hq
  apply mul_left_cancel₀ ht
  dsimp [total,polar] at hp ⊢
  linear_combination calcCube-e^3*hp

public theorem secant_product {n r e s v : ℤ} {P Q R h : Fin 3 → ℤ}
    (he : e≠0) (hv : v≠0) (hr : r≠0) (hs : s≠0)
    (hre : IsCoprime e r) (hsv : IsCoprime v s) (hne : e*s-r*v≠0)
    (hp : total P=n*2^3) (hq : total Q=n*e^3) (hR : total R=n*v^3)
    (hQline : ∀ j, e*P j+r*h j=2*Q j) (hRline : ∀ j, v*P j+s*h j=2*R j) :
    (total h).natAbs=content (total h) (3*polar h P) (3*polar P h)*(e*v).natAbs :=
  denominator_product he hv hre hsv hne (direction_equation hr hp hq hQline)
    (direction_equation hs hp hR hRline)

end ThreeCubesResearch.PrimitiveSecantDirection
