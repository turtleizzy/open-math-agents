import EisensteinResidual
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! A primitive Eisenstein norm that is a cube yields a factorization of the
coordinate sum into three rational integers, one equal to the sum of the other two. -/

namespace ThreeCubesResearch.EisensteinCube
open EisensteinResidual QuadraticAlgebra

def realCube (r s : ℤ) := r^3+s^3-3*r*s^2
def imagCube (r s : ℤ) := 3*r*s*(r-s)

private def omegaE : Eis := ⟨0,1⟩
private def delta : Eis := omegaE-star omegaE

private theorem delta_sq : delta^2=(-3:Eis) := by decide +kernel

theorem conjugates_coprime {a b : ℤ} (h : IsCoprime a b)
    (h3 : IsCoprime 3 (a^2-a*b+b^2)) :
    IsCoprime (⟨a,b⟩:Eis) (star (⟨a,b⟩:Eis)) := by
  obtain ⟨k,l,kl⟩ := h
  obtain ⟨c,d,cd⟩ := h3
  let A : Eis := ⟨a,b⟩
  let L := (l:Eis)-(k:Eis)*star omegaE
  let M := (k:Eis)*omegaE-(l:Eis)
  have lin : L*A+M*star A=delta := by
    ext <;> simp [A,L,M,delta,omegaE,re_mul,im_mul] <;> first | linear_combination kl | linear_combination 2*kl
  have normA : A*star A=((a^2-a*b+b^2:ℤ):Eis) := by
    rw [←algebraMap_norm_eq_mul_star]
    simp [norm_formula,A]
  have cde : (c:Eis)*3+(d:Eis)*((a^2-a*b+b^2:ℤ):Eis)=1 := by exact_mod_cast cd
  refine ⟨-(c:Eis)*delta*L+(d:Eis)*star A,-(c:Eis)*delta*M,?_⟩
  change (-(c:Eis)*delta*L+(d:Eis)*star A)*A+(-(c:Eis)*delta*M)*star A=1
  linear_combination -(c:Eis)*delta*lin - (c:Eis)*delta_sq + (d:Eis)*normA + cde

private theorem unit_range {z : Eis} (h : IsUnit z) :
    -1≤z.re ∧ z.re≤1 ∧ -1≤z.im ∧ z.im≤1 := by
  have hn := (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp h)
  have pos := norm_nonneg z
  have E : z.norm=1 := by rcases Int.isUnit_iff.mp hn with hh | hh <;> omega
  rw [norm_formula] at E
  have hre : 3*z.re^2≤4 := by nlinarith [sq_nonneg (z.re-2*z.im)]
  have him : 3*z.im^2≤4 := by nlinarith [sq_nonneg (z.im-2*z.re)]
  constructor
  · by_contra! bad; nlinarith [Int.mul_self_le_mul_self (by decide : 0≤(2:ℤ)) (show 2≤ -z.re by omega)]
  constructor
  · by_contra! bad; nlinarith [Int.mul_self_le_mul_self (by decide : 0≤(2:ℤ)) (show 2≤ z.re by omega)]
  constructor
  · by_contra! bad; nlinarith [Int.mul_self_le_mul_self (by decide : 0≤(2:ℤ)) (show 2≤ -z.im by omega)]
  · by_contra! bad; nlinarith [Int.mul_self_le_mul_self (by decide : 0≤(2:ℤ)) (show 2≤ z.im by omega)]

theorem unit_cases (e : Eisˣ) :
    ((e:Eis).re,(e:Eis).im) ∈ ([(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] : List (ℤ×ℤ)) := by
  have hn := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp e.isUnit
  have nn := norm_nonneg (e:Eis)
  have E : (e:Eis).norm=1 := by rcases Int.isUnit_iff.mp hn with h|h <;> omega
  rw [norm_formula] at E
  obtain ⟨lo,up,lo',up'⟩ := unit_range e.isUnit
  generalize hi : (e:Eis).re=i at *
  generalize hj : (e:Eis).im=j at *
  interval_cases i <;> interval_cases j <;> norm_num at *

private theorem coords (d : Eis) :
    (d^3).re=realCube d.re d.im ∧ (d^3).im=imagCube d.re d.im := by
  constructor <;> simp [pow_succ,re_mul,im_mul,realCube,imagCube] <;> ring

theorem parametrized {a b w : ℤ} (hab : IsCoprime a b)
    (h3 : IsCoprime 3 (a^2-a*b+b^2)) (con : a≡b [ZMOD 3]) (un : ¬3∣a)
    (cube : a^2-a*b+b^2=w^3) :
    ∃ r s : ℤ, a=realCube r s-imagCube r s ∧ b=realCube r s := by
  let A : Eis := ⟨a,b⟩
  have prod : A*star A=(w:Eis)^3 := by
    rw [←algebraMap_norm_eq_mul_star]
    have e : A.norm=w^3 := by simpa [norm_formula,A] using cube
    rw [e]; simp
  obtain ⟨d,unit,he⟩ := exists_associated_pow_of_mul_eq_pow' (conjugates_coprime hab h3) prod
  let R := realCube d.re d.im
  let S := imagCube d.re d.im
  have rc := congrArg QuadraticAlgebra.re he
  have ic := congrArg QuadraticAlgebra.im he
  have e1 : a=R*(unit:Eis).re-S*(unit:Eis).im := by
    simpa [A,R,S,re_mul,(coords d).1,(coords d).2,sub_eq_add_neg,mul_assoc] using rc.symm
  have e2 : b=R*(unit:Eis).im+S*(unit:Eis).re-S*(unit:Eis).im := by
    simpa [A,R,S,im_mul,(coords d).1,(coords d).2,sub_eq_add_neg,mul_assoc,add_comm,add_left_comm,add_assoc] using ic.symm
  have hS : 3∣S := ⟨d.re*d.im*(d.re-d.im),by dsimp [S,imagCube]; ring⟩
  obtain ⟨c,hc⟩ := hS
  have hu := unit_range unit.isUnit
  generalize hr : (unit:Eis).re=i at *
  generalize hi : (unit:Eis).im=j at *
  obtain ⟨lo,up,lo',up'⟩ := hu
  have cc : a%3=b%3 := con
  have ua : a%3≠0 := by simpa [Int.dvd_iff_emod_eq_zero] using un
  interval_cases i <;> interval_cases j <;> simp only [mul_neg,mul_one,mul_zero,add_zero,zero_add,sub_zero,sub_neg_eq_add] at e1 e2
  all_goals try omega
  all_goals first
    | exact ⟨d.re,d.im,e1,by dsimp [R,S] at e2 ⊢; linarith⟩
    | refine ⟨-d.re,-d.im,?_,?_⟩ <;> dsimp [R,S,realCube,imagCube] at e1 e2 ⊢ <;> first | linear_combination e1 | linear_combination e2

theorem sum_factors (r s : ℤ) :
    (realCube r s-imagCube r s)+realCube r s=(r+s)*(r-2*s)*(2*r-s) := by
  unfold realCube imagCube; ring

end ThreeCubesResearch.EisensteinCube
