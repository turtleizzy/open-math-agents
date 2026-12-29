import Dec29ICNDyadicShift

/-! The angular polynomial at the last dyadic break cannot be a cube. -/
namespace ThreeCubesResearch.ICN.Dyadic
open Polynomial

private theorem plus_nz (e:ℕ) (ep : 0<e) : (X:P)^e+1 ≠ 0 := by
  intro hz
  have a:=congrArg (fun p:P => eval 0 p) hz
  simp [zero_pow ep.ne'] at a

theorem root_not_dvd (e:ℕ) (ep : 0<e) : ¬3∣rootMultiplicity (1:K) (X^e+1) := by
  have n:=plus_nz e ep
  by_cases w : 2∣e
  · obtain ⟨j,ej⟩:=w
    have jp : 0<j := by omega
    have jn := plus_nz j jp
    have q : (X:P)^e+1=(X^j+1)*(X^j+1) := by
      rw [←sq,add_pow_expChar,one_pow,←pow_mul,ej,mul_comm 2 j]
    rw [q,rootMultiplicity_mul (mul_ne_zero jn jn)]
    have h:=root_not_dvd j jp
    omega
  have m : IsRoot ((X:P)^e+1) 1 := by
    rw [IsRoot,eval_add,eval_one,eval_pow,eval_X,one_pow,CharTwo.add_self_eq_zero]
  have a : rootMultiplicity (1:K) (X^e+1) ≠ 0 :=
    fun z=>n (rootMultiplicity_eq_zero_iff.mp z m)
  have b : ¬1<rootMultiplicity (1:K) (X^e+1) := by
    intro f
    have dr:=(one_lt_rootMultiplicity_iff_isRoot n).mp f |>.2
    rw [IsRoot,map_add,derivative_pow,derivative_one,add_zero,derivative_X,mul_one,eval_mul,eval_C,eval_pow,
      eval_X,one_pow,mul_one] at dr
    exact w ((CharP.cast_eq_zero_iff K 2 e).mp dr)
  omega
termination_by e
decreasing_by omega

theorem no_angular_cube (e j:ℕ) (ep : 0<e) (z:P) :
    X^j*(X^e+1)≠z^3 := by
  intro h
  have xn : (X:P)^j≠0 := pow_ne_zero _ X_ne_zero
  have un := mul_ne_zero xn (plus_nz e ep)
  have zn : z≠0 := by intro a;rw [a] at h;rw [zero_pow (by decide : 3≠0)] at h;exact un h
  have k:=congrArg (fun p:P=>rootMultiplicity 1 p) h
  have b : rootMultiplicity (1:K) (X^j)=0 := rootMultiplicity_eq_zero
      (by simp [IsRoot])
  rw [rootMultiplicity_mul un,b,zero_add,pow_succ,sq,
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero zn zn) zn),
    rootMultiplicity_mul (mul_ne_zero zn zn)] at k
  exact root_not_dvd e ep (by omega)

#print axioms root_not_dvd
#print axioms no_angular_cube
end ThreeCubesResearch.ICN.Dyadic
