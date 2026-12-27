import Dec26CuspUnit
import QuadraticIntegralPairFibers

/-! An everywhere locally soluble family with a prescribed parameter v. -/
namespace ThreeCubesResearch.CuspIndex
open Polynomial PairSumFibers QuadraticIntegralPairFibers

theorem of_unit {R : Type*} [CommRing R] {s F z d : R} (hu : IsUnit F)
    (e : 3*s*d^2+4*z^3= -F) (v : R) :
    ∃ k w : R, cubicValue s F v k w= -1 := by
  obtain ⟨i,hi⟩ := hu.exists_right_inv
  let k := i*(z+3*s*v^2)
  let w := -i*(d+2*v*z)
  have hz : z=F*k-3*s*v^2 := by
    unfold k
    linear_combination -(z+3*s*v^2)*hi
  have hd : d= -F*w-2*v*z := by
    unfold w
    linear_combination -(d+2*v*z)*hi
  exact ⟨k,w,hu.mul_left_cancel (by rw [multiply_value hz hd,e,mul_neg_one])⟩

variable {n s F v : ℤ} {p : ℕ} [hp : Fact p.Prime]

theorem at_factor (hc : IsCoprime F (6*s*v)) (hf : (F:ZMod p)=0) :
    ∃ k : ℤ_[p], cubicValue (s:ℤ_[p]) F v k 0= -1 := by
  have hd : IsCoprime F (36*s^2*v^4) := by
    rw [show 36*s^2*v^4=(6*s*v)^2*v^2 by ring]
    exact hc.pow_right.mul_right hc.of_mul_right_right.pow_right
  obtain ⟨a,b,e⟩ := hd
  have e' := congrArg (Int.castRingHom (ZMod p)) e
  simp only [map_add,map_mul,map_pow,map_one,Int.coe_castRingHom,hf,mul_zero,zero_add] at e'
  have hn : ((36:ℤ):ZMod p)*(s:ZMod p)^2*(v:ZMod p)^4≠0 := by
    intro hh
    rw [hh,mul_zero] at e'
    exact zero_ne_one e'
  let H : ℤ[X] := C (4*F^2)*X^3-C (24*F*s*v^2)*X^2+C (36*s^2*v^4)*X+1
  have hh : ((H.eval (-b):ℤ):ZMod p)=0 := by
    simp only [H,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_pow,eval_one]
    push_cast
    push_cast at e'
    rw [hf]
    linear_combination -e'
  have hu : ((H.derivative.eval (-b):ℤ):ZMod p)≠0 := by
    simp only [H,derivative_add,derivative_sub,derivative_mul,derivative_C,
      derivative_X_pow,derivative_X,derivative_one,eval_add,eval_mul,eval_sub,eval_C,
      eval_X,eval_pow,eval_one,eval_zero]
    simpa [hf] using hn
  obtain ⟨k,hk,_⟩ := hensel_simple H (-b) hh hu
  simp only [H,map_add,map_sub,map_mul,map_pow,map_one,aeval_X,aeval_C] at hk
  simp only [algebraMap_int_eq,Int.coe_castRingHom] at hk
  push_cast at hk
  refine ⟨k,?_⟩
  unfold cubicValue
  linear_combination hk

theorem local_value (hc : IsCoprime (s^3-4*n) (6*s*v))
    (hl : ∃ x z : ℤ_[p], x^3+((s:ℤ_[p])-x)^3+z^3=n) :
    ∃ k w : ℤ_[p], cubicValue (s:ℤ_[p]) (s^3-4*n) v k w= -1 := by
  by_cases hd : (p:ℤ) ∣ s^3-4*n
  · obtain ⟨k,hk⟩ := at_factor (p:=p) hc
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd)
    push_cast at hk
    exact ⟨k,0,hk⟩
  · have co := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hd
    have hu : IsUnit ((s^3-4*n:ℤ):ℤ_[p]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_intCast_eq_one_iff.mpr co.symm)
    push_cast at hu
    obtain ⟨x,z,e⟩ := hl
    exact of_unit hu (z:=z) (d:=2*x-s) (by linear_combination 4*e) _

theorem sign_coprime (n : ℤ) (h₄ : n%9≠4) (h₅ : n%9≠5) :
    IsCoprime (pairSum n ^ 3-4*n) (6*pairSum n) := by
  have a : ¬(2:ℤ) ∣ pairSum n ^ 3-4*n := by
    rcases unit_sum n with e|e <;> rw [e] <;> norm_num <;> omega
  have b : ¬(3:ℤ) ∣ pairSum n ^ 3-4*n := by
    unfold pairSum
    split <;> norm_num <;> omega
  have co : IsCoprime (pairSum n ^ 3-4*n) 6 := by
    rw [show (6:ℤ)=2*3 by norm_num]
    exact (Int.prime_two.coprime_iff_not_dvd.mpr a).symm.mul_right
      ((show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.mpr b).symm
  rcases unit_sum n with e|e
  · simpa [e] using co
  · simpa [e] using co.neg_right

theorem local_all (n : ℤ) (h₄ : n%9≠4) (h₅ : n%9≠5) (v : ℤ)
    (co : IsCoprime (pairSum n ^ 3-4*n) v) (p : ℕ) [Fact p.Prime] :
    ∃ k w : ℤ_[p], cubicValue (pairSum n:ℤ_[p]) (pairSum n ^ 3-4*n) v k w= -1 :=
  local_value ((sign_coprime n h₄ h₅).mul_right co) (everywhere n h₄ h₅ p)

#print axioms at_factor
#print axioms local_value
#print axioms local_all

end ThreeCubesResearch.CuspIndex
