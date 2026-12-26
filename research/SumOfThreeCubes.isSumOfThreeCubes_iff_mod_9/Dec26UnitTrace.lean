import Dec26UnitBasic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.FieldSimp

/-! Cubes of algebraic units fixed by one automorphism. -/
namespace ThreeCubesResearch.UnitCubes
open Polynomial
variable {K : Type*} [Field K]

def span (σ : K ≃+* K) : AddSubgroup K :=
  AddSubgroup.closure {x | ∃ a b : K, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧
    σ a = a ∧ σ b = b ∧ a*b=1 ∧ x=a^3}

theorem one_mem (σ : K ≃+* K) : (1:K) ∈ span σ :=
  AddSubgroup.subset_closure ⟨1,1,isIntegral_one,isIntegral_one,map_one σ,map_one σ,
    one_mul _,(one_pow 3).symm⟩

private theorem integral_of_quadratic {t a : K} (ht : IsIntegral ℤ t)
    (he : a^2-t*a+1=0) : IsIntegral ℤ a := by
  let S := integralClosure ℤ K
  let v : S := ⟨t, (mem_integralClosure_iff ℤ K).mpr ht⟩
  apply isIntegral_trans (A:=S)
  refine ⟨X^2+(C (-v)*X+C 1),monic_X_pow_add (by exact degree_linear_lt),?_⟩
  change aeval a (X^2+(C (-v)*X+C 1)) = 0
  simp only [map_add,map_pow,map_mul,map_neg,aeval_X,aeval_C,map_one]
  change a^2+(-t*a+1)=0
  linear_combination he

variable [CharZero K]

theorem trace_mem {σ : K ≃+* K} {t d : K}
    (ht : IsIntegral ℤ t) (hf : σ t=t) (hd : σ d=d) (h : d^2=t^2-4) :
    T t ∈ span σ := by
  let a := (t+d)/2
  let b := (t-d)/2
  have ha : σ a = a := by simp [a,hf,hd,map_ofNat]
  have hb : σ b = b := by simp [b,hf,hd,map_ofNat]
  have hu : a*b=1 := by unfold a b; linear_combination -h/4
  have he : t=a+b := by unfold a b; ring
  have hi : IsIntegral ℤ a := integral_of_quadratic ht (by rw [he]; linear_combination -hu)
  have hj : IsIntegral ℤ b := integral_of_quadratic ht (by rw [he]; linear_combination -hu)
  have h1 : a^3 ∈ span σ :=
    AddSubgroup.subset_closure ⟨a,b,hi,hj,ha,hb,hu,rfl⟩
  have h2 : b^3 ∈ span σ :=
    AddSubgroup.subset_closure ⟨b,a,hj,hi,hb,ha,(mul_comm b a).trans hu,rfl⟩
  have H : T t = a^3+b^3 := by
    unfold T
    rw [he]
    linear_combination 3*(a+b)*hu
  rw [H]
  exact (span σ).add_mem h1 h2

omit [CharZero K] in

theorem colors [IsAlgClosed K] (σ : K ≃+* K) {b : K} (hb : σ b=b) :
    ∃ c : ℕ → Bool, ∀ i j : ℕ, c i = c j →
      ∃ w : K, σ w=w ∧ w^2=(b+2*i)*(b+2*j) := by
  classical
  have h (i : ℕ) := IsAlgClosed.exists_pow_nat_eq (b+2*(i:K)) (by decide : 0 < 2)
  choose w hw using h
  have e (i : ℕ) : σ (w i) = w i ∨ σ (w i) = -w i := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,hw]
    simp [hb,map_ofNat]
  refine ⟨fun i => decide (σ (w i) = w i),?_⟩
  intro i j H
  refine ⟨w i*w j,?_,by rw [mul_pow,hw,hw]⟩
  simp only [decide_eq_decide] at H
  rw [map_mul]
  by_cases hi : σ (w i)=w i
  · rw [hi,H.mp hi]
  · rw [(e i).resolve_left hi,(e j).resolve_left (mt H.mpr hi),neg_mul_neg]

end ThreeCubesResearch.UnitCubes
