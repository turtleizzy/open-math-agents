import Dec30LFEstimate

/-! Orthogonality on ternary labels over the field of seven elements. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


open QC.Kit
variable {ι : Type} {κ : ℕ → ι}

variable {k : ℕ} {a' b' x' y' z' : Labels k}

local instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

def root7 (u : Fin 3) : ZMod 7 := 2^u.val
def prod3 (x y : Labels k) : Fin 3 := ∑ i, x i*y i

theorem root7_add : ∀ x y : Fin 3, root7 (x+y) = root7 x*root7 y := by decide

theorem root7_ne : ∀ x : Fin 3, root7 x ≠ 0 := by decide

theorem prod3_add (x y z : Labels k) : prod3 (x+y) z = prod3 x z + prod3 y z := by
  simp [prod3,add_mul,sum_add_distrib]

theorem prod3_comm (x y : Labels k) : prod3 x y = prod3 y x := by
  unfold prod3
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem prod3_sub (x y z : Labels k) : prod3 x (y-z) = prod3 x y - prod3 x z := by
  simp [prod3,mul_sub,sum_sub_distrib]

theorem seven_orth (x : Labels k) :
    (∑ y : Labels k, root7 (prod3 y x)) = if x=0 then 3^k else 0 := by
  split
  · next e =>
    subst x
    have h : root7 0=1 := by decide
    simp [prod3,h,Labels]
  next ne =>
    obtain ⟨i,t⟩ := Function.ne_iff.mp ne
    have w : root7 (x i) ≠ 1 :=
      (show ∀ u : Fin 3, u ≠ 0 → root7 u ≠ 1 by decide) (x i) t
    let v : Labels k := Pi.single i 1
    have e : prod3 v x=x i := by simp [v,prod3,Pi.single_apply]
    have s := Equiv.sum_comp (Equiv.addRight v) (fun y => root7 (prod3 y x))
    change (∑ y : Labels k, root7 (prod3 (y+v) x)) = _ at s
    simp_rw [prod3_add,e,root7_add,←sum_mul] at s
    exact (mul_eq_zero.mp (show (∑ y : Labels k, root7 (prod3 y x))*(root7 (x i)-1)=0
      by rw [mul_sub,mul_one,sub_eq_zero];exact s)).resolve_right (sub_ne_zero.mpr w)

def coeff7 (f : Labels k → Fin 3) (y : Labels k) :=
    ∑ x : Labels k, root7 (prod3 y x)*root7 (f x)

theorem live7 (f : Labels k → Fin 3) : ∃ y, coeff7 f y ≠ 0 := by
  by_contra z
  push Not at z
  have s : (∑ y : Labels k, coeff7 f y) = 3^k*root7 (f 0) := by
    unfold coeff7
    rw [sum_comm]
    simp_rw [←sum_mul,seven_orth,ite_mul,zero_mul]
    simp
  simp only [z,sum_const_zero] at s
  exact (mul_ne_zero (pow_ne_zero k (by decide : (3:ZMod 7) ≠ 0)) (root7_ne _)) s.symm

#print axioms live7

end
end ThreeCubesResearch.LF
