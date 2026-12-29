import Dec29BallNormGeneric
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.Algebra.CharP.Lemmas

/-! The degree obstruction on a finite algebra in residue characteristic three, including multiplicities. -/
namespace ThreeCubesResearch.BallNorm

theorem slice_equation {R : Type*} [CommRing R] (w t g s : R)
    (hg : g^3=3) :
    1+t^3+(w-1-t+g*s)^3-w^3 =
    3*(s^3+g*(w-1-t)^2*s+g^2*(w-1-t)*s^2-(1+t)*(w-1)*(w-t)) := by
  linear_combination s^3*hg

theorem norm_eq {K S : Type*} [Field K] [CharP K 3] [CommRing S]
    [Algebra K S] [CharP S 3] (x : S) (a : K) {D : ℕ}
    (h : (x-algebraMap K S a)^D=0) :
    Algebra.norm K x=a^Module.finrank K S := by
  have hz : (x-algebraMap K S a)^(3^D)=0 := by
    rw [show 3^D=D+(3^D-D) by have := Nat.lt_pow_self (n:=D) (a:=3) (by decide); omega,
      pow_add,h,zero_mul]
  rw [sub_pow_char_pow] at hz
  have he := congrArg (Algebra.norm K) (sub_eq_zero.mp hz)
  rw [map_pow,map_pow,Algebra.norm_algebraMap] at he
  have cancel (z w : K) (n : ℕ) (h : z^(3^n)=w^(3^n)) : z=w := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ,pow_mul,pow_mul] at h
      exact ih (frobenius_inj K 3 h)
  exact cancel _ _ _ he

variable {k S : Type*} [Field k] [CharP k 3] [CommRing S]
    [Algebra (RatFunc k) S] [CharP S 3]

theorem residue_degree {w s : S} {D : ℕ} (hw : w^D=0)
    (h : let t := algebraMap (RatFunc k) S RatFunc.X
         s^3=(1+t)*(w-1)*(w-t)) :
    3 ∣ Module.finrank (RatFunc k) S := by
  let t := algebraMap (RatFunc k) S RatFunc.X
  let a : RatFunc k := RatFunc.C 1*RatFunc.X*(RatFunc.X+1)
  have hh : (s^3-algebraMap (RatFunc k) S a)^D=0 := by
    rw [show s^3-algebraMap (RatFunc k) S a = w*((1+t)*(w-1-t)) by
      rw [h]
      simp only [a,t,map_mul,map_add,map_one,one_mul]
      ring, mul_pow,hw,zero_mul]
  have hq := norm_eq _ _ hh
  rw [map_pow] at hq
  exact generic_power one_ne_zero hq

#print axioms slice_equation
#print axioms norm_eq
#print axioms residue_degree

end ThreeCubesResearch.BallNorm
