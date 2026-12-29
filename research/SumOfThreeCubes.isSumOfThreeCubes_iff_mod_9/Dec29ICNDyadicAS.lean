import Mathlib

/-! A polynomial Artin–Schreier obstruction on a shifted dyadic disc. -/
namespace ThreeCubesResearch.ICN.Dyadic
open Polynomial
abbrev K := ZMod 2
abbrev P := K[X]

private theorem t : (2:P)=0 := by simpa using CharP.cast_eq_zero P 2
private theorem th : (3:P)=1 := by linear_combination t
private theorem dsq (p:P) : derivative (p^2)=0 := by
  rw [derivative_pow,CharP.cast_eq_zero K 2];simp

theorem square {p:P} (h : derivative p=0) : ∃q:P, p=q^2 := by
  refine ⟨contract 2 p,?_⟩
  have frob : frobenius K 2 = RingHom.id K := by
    ext x
    change x^2=x
    exact (show ∀ x:K, x^2=x by decide +kernel) x
  rw [← map_frobenius_expand 2, frob, map_id, expand_contract 2 h (by decide)]

theorem const_one {p:P} (d : p.natDegree=0) (h : p≠0) : p=1 := by
  obtain ⟨x,rfl⟩ := natDegree_eq_zero.mp d
  have x1 : x=1 := (show ∀ x : K, x ≠ 0 → x=1 by decide +kernel) x (by simpa using h)
  rw [x1,C_1]

theorem eq_degrees {u y l : P} {c : K} (dl : l.natDegree=1)
    (du : u.natDegree≠0)
    (h : (l+1)*(y^2+y)= l*(u^3+C c)) :
    2*y.natDegree=3*u.natDegree := by
  have un : u≠0 := fun e => du (by rw [e,natDegree_zero])
  have ln : l≠0 := by intro e;rw [e,natDegree_zero] at dl;omega
  have e : (u^3+C c).natDegree=3*u.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_pow]
    rw [natDegree_pow,natDegree_C];omega
  have n : u^3+C c≠0 := by intro z;rw [z,natDegree_zero] at e;omega
  have w : (l+1).natDegree=1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt,dl]
    rw [dl,natDegree_one];omega
  have a := congrArg natDegree h
  rw [natDegree_mul ln n,e,dl] at a
  have z := natDegree_mul_le (p:=l+1) (q:=y^2+y)
  have b := natDegree_add_le (y^2) y
  rw [natDegree_pow] at b
  have yp : y.natDegree≠0 := by omega
  rw [natDegree_add_eq_left_of_natDegree_lt (p:=y^2) (q:=y)
    (by rw [natDegree_pow];omega),natDegree_pow] at z
  have n1 : l+1≠0 := by intro f;rw [f,natDegree_zero] at w;omega
  have n2 : y^2+y≠0 := by
    intro f;rw [f,mul_zero,natDegree_zero] at a;omega
  rw [natDegree_mul n1 n2,w,natDegree_add_eq_left_of_natDegree_lt
    (by rw [natDegree_pow];omega),natDegree_pow] at a
  omega

theorem formula {u y l : P} {c : K} (d : derivative l=1)
    (h : (l+1)*(y^2+y)= l*(u^3+C c)) :
    u^2*(u+l*(l+1)*derivative u)=(l+1)^2*derivative y+C c := by
  have e := congrArg (fun p : P => derivative p) h
  simp only [derivative_mul,map_add,derivative_one,dsq,derivative_C,d,
    add_zero,zero_add,one_mul] at e
  have tc : C (3:K)=1 := by rw [map_ofNat];exact th
  rw [derivative_pow] at e
  norm_num at e
  rw [tc,one_mul] at e
  linear_combination h-(l+1)*e-C c*t

theorem small {u y l:P} {c:K} (ld : l.natDegree=1)
    (du : u.natDegree=2) (h : (l+1)*(y^2+y)=l*(u^3+C c))
    (g : u+l*(l+1)*derivative u=1) : False := by
  have a : (l+1).natDegree=1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt,ld]
    rw [ld,natDegree_one];omega
  have ln : l≠0 := by intro z;rw [z,natDegree_zero] at ld;omega
  have an : l+1≠0 := by intro z;rw [z,natDegree_zero] at a;omega
  have f : u=1+l*(l+1)*derivative u := by
    linear_combination g-l*(l+1)*derivative u*t
  have dn : derivative u≠0 := by
    intro z;rw [z,mul_zero,add_zero] at f;rw [f,natDegree_one] at du;omega
  have d := congrArg natDegree f
  rw [add_comm,natDegree_add_eq_left_of_natDegree_lt] at d
  swap
  · rw [natDegree_one,natDegree_mul (mul_ne_zero ln an) dn,natDegree_mul ln an,ld,a];omega
  rw [natDegree_mul (mul_ne_zero ln an) dn,natDegree_mul ln an,ld,a] at d
  have gd := const_one (by omega : (derivative u).natDegree=0) dn
  rw [gd,mul_one] at f
  have eq : C c=1 := by
    have ds : l+1 ∣ 1+C c := by
      refine ⟨y^2+y+(u^3+C c)+l*(1+u+u^2),?_⟩
      linear_combination -h-(1+u+u^2)*f-(l*(u^3+C c)+l*(l+1)*(1+u+u^2))*t
    by_contra bad
    have nd : 1+C c≠0 := by
      intro z
      exact bad (by linear_combination z-t)
    have z := natDegree_le_of_dvd ds nd
    have q := natDegree_add_le (1:P) (C c)
    rw [natDegree_one,natDegree_C] at q
    omega
  rw [eq,f] at h
  have j : y^2+y=l^6+l^3+l^2 := by
    apply mul_left_cancel₀ an
    linear_combination h+(l+l^2+2*l^3+3*l^4+3*l^5+l^6)*t
  let Y:=y+l^3
  have ass : Y^2+Y=l^2 := by
    dsimp [Y]
    linear_combination j+(y*l^3+l^3+l^6)*t
  have z:=congrArg (fun p:P=>derivative p) ass
  simp only [map_add,dsq,zero_add] at z
  have z2 := congrArg natDegree ass
  by_cases b : Y.natDegree=0
  · have hb := natDegree_add_le (Y^2) Y
    rw [natDegree_pow] at hb
    rw [natDegree_pow,ld] at z2
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow];omega),
    natDegree_pow,natDegree_pow,ld] at z2
  obtain ⟨q,hq⟩ := square z
  rw [hq,natDegree_pow] at z2
  omega

#print axioms square
#print axioms formula
#print axioms eq_degrees
#print axioms small
end ThreeCubesResearch.ICN.Dyadic
