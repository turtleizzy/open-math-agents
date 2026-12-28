import Dec26GridCubic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

abbrev E (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) (-1)

def put (x : R) : E R := ⟨x,0⟩

def twin (B : Vec (E R)) : Vec (E R) := ⟨star B.r,star B.s,star B.t⟩

def pol (x y : E R) : R :=
  2*x.re*y.re-x.re*y.im-x.im*y.re+2*x.im*y.im

/-- Coordinates of the product of a cubic element and its conjugate
under the involution on the Eisenstein coefficients. -/
def factor (n : R) (B : Vec (E R)) : Vec R :=
  ⟨B.r.norm+n*pol B.s B.t,pol B.r B.s+n*B.t.norm,pol B.r B.t+B.s.norm⟩

structure Lift (n m : R) (A : Vec R) (B : Vec (E R)) (x y z : R) : Prop where
  row : mul n A (factor n B)=sc m (thetaSub z)
  col : N (put n) B=⟨m*x,m*y⟩
  balance : N n A=m*(x+y)

def Soluble (n m : R) :=
  ∃ (A : Vec R) (B : Vec (E R)) (x y z : R), Lift n m A B x y z

def Full (n m : R) :=
  ∃ (A : Vec R) (B : Vec (E R)) (x y z : R), Lift n m A B x y z ∧ x^3+y^3+z^3=n

theorem Full.soluble {n m : R} (h : Full n m) : Soluble n m := by
  obtain ⟨a,b,x,y,z,h,_⟩ := h
  exact ⟨a,b,x,y,z,h⟩

theorem norm_eq (x : E R) : x.norm=x.re^2-x.re*x.im+x.im^2 := by
  rw [norm_def]
  ring

theorem pol_eq (x y : E R) : put (pol x y)=x*star y+y*star x := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  apply QuadraticAlgebra.ext <;>
    simp only [put,pol,star_mk,re_add,im_add,re_mul,im_mul] <;> ring

theorem norm_put (x : E R) : put x.norm=x*star x := by
  simpa only [algebraMap_eq,put] using algebraMap_norm_eq_mul_star x

theorem norm_factor (n : R) (B : Vec (E R)) :
    N n (factor n B)=(N (put n) B).norm := by
  let f := algebraMap R (E R)
  have i : Function.Injective f := fun _ _ e => congrArg re e
  have h : N (put n) (twin B)=star (N (put n) B) := by
    have u : star (put n)=put n := by simp [put,star_mk]
    simp only [twin,N,star_add,star_sub,star_pow,star_ofNat,star_mul,u]
    ring
  let V := factor n B
  have c : (⟨put V.r,put V.s,put V.t⟩ : Vec (E R)) = mul (put n) B (twin B) := by
    change (⟨f V.r,f V.s,f V.t⟩ : Vec (E R))=_
    apply Vec.ext <;> simp only [V,factor,map_add,map_mul,mul,twin]
    all_goals
      simp only [show ∀ a : R, f a=put a from fun _ => rfl,pol_eq,norm_put]
    all_goals ring
  apply i
  change f (N n V)=_
  have hf (a : R) : f a=put a := rfl
  have k : f (N n V) = N (put n) ⟨put V.r,put V.s,put V.t⟩ := by
    simp only [N,map_sub,map_add,map_mul,map_pow,map_ofNat]
    simp only [hf]
  rw [k,c,norm_mul,h,hf,norm_put]

#print axioms norm_factor

end ThreeCubesResearch.FixedGrid
