import Dec28XSTriFD
import Dec28XSTriSimple

/-! Integral approximations to a square root with nonzero top difference.
All denominators cleared here are units at three. -/
namespace ThreeCubesResearch.XS.Tri

open Differences

structure Taylor (k : ℕ) where
  B : ℤ
  C : ℤ
  P : ℤ → ℤ
  V : ℤ → ℤ
  R : ℤ → ℤ
  bpos : 0<B
  unit : ¬3∣B
  nz : C≠0
  vpos : Positive V
  rpos : Positive R
  v0 : 0<V 0
  r0 : 0<R 0
  val : ∀ x : ℤ, B-P x=x*V x
  res : ∀ x : ℤ, P x^2-B^2*(1-x)=x^(k+1)*R x
  top : ∀ (x : ℤ) (i : ℕ), D k (fun j => P (x*j)) i=C*x^k

theorem Taylor.one : Nonempty (Taylor 1) := by
  refine ⟨⟨2,-1,fun x => 2-x,fun _ => 1,fun _ => 1,
    by decide,by decide,by decide,Positive.constant 1 (by decide),Positive.constant 1 (by decide),
    by decide,by decide,fun x => by ring,fun x => by ring,?_⟩⟩
  intro x i
  rw [D_succ]
  simp only [D,Nat.cast_add,Nat.cast_one]
  ring

theorem Taylor.next {k : ℕ} (t : Taylor k) : Nonempty (Taylor (k+1)) := by
  obtain ⟨H,hH,eH⟩ := t.rpos.split
  have pb := t.bpos
  have pv := t.v0
  have pr := t.r0
  have ph := hH.zero_le
  refine ⟨⟨2*t.B*t.B,-t.R 0*((k+1).factorial:ℤ),
    fun x => 2*t.B*t.P x-t.R 0*x^(k+1),
    fun x => 2*t.B*t.V x+t.R 0*x^k,
    fun x => 4*t.B^2*H x+4*t.B*t.R 0*t.V x+(t.R 0)^2*x^k,
    by positivity,unit_mul (unit_mul (by decide) t.unit) t.unit,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact mul_ne_zero (neg_ne_zero.mpr pr.ne') (by positivity)
  · exact ((Positive.constant _ (by positivity)).mul t.vpos).add
      ((Positive.constant _ pr.le).mul (Positive.monomial k))
  · exact (((Positive.constant _ (by positivity)).mul hH).add
      ((Positive.constant _ (by positivity)).mul t.vpos)).add
      ((Positive.constant _ (sq_nonneg _)).mul (Positive.monomial k))
  · positivity
  · positivity
  · intro x
    rw [pow_succ]
    linear_combination 2*t.B*t.val x
  · intro x
    rw [pow_succ _ (k+1),pow_succ _ k]
    have a := t.res x
    rw [pow_succ] at a
    linear_combination 4*t.B^2*a+4*t.B^2*(x^k*x)*(eH x)+
      4*t.B*t.R 0*(x^k*x)*(t.val x)
  · intro x i
    rw [Dsub _ (fun j => 2*t.B*t.P (x*j)) (fun j => t.R 0*(x*j)^(k+1)),
      Dscale _ _ (fun j => t.P (x*j)),Dscale _ _ (fun j => (x*(j:ℤ))^(k+1)),
      Dpower,D_succ,t.top,t.top]
    ring

theorem taylor (k : ℕ) (hk : 0<k) : Nonempty (Taylor k) := by
  induction k, hk using Nat.le_induction with
  | base => exact Taylor.one
  | succ j hj ih =>
    obtain ⟨t⟩ := ih
    exact t.next

#print axioms Taylor.next
#print axioms taylor
end ThreeCubesResearch.XS.Tri
