import Dec30LBCenter

/-! Canceling content retains more than a cube root of the initial modulus. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}


theorem gain (pa : 0 < A) (pg : 0 < d) (ge : d ≤ b) (ne : W ≠ 0)
    (h : tight A (q*d) ((b:ℤ) • W)) :
    tight A q W ∧ q*d < q^3 := by
  have hs := sz_pos ne
  unfold tight at *
  rw [sc_sz,abs_of_nonneg (Int.natCast_nonneg _),Nat.cast_mul] at h
  have w : (A:ℤ)*sz W^3*d < (q:ℤ)^2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (d:ℤ))
    rw [show (A:ℤ)*sz W^3*d*d^2 = (A:ℤ)*(d*sz W)^3 by ring,←mul_pow]
    exact lt_of_le_of_lt (by gcongr) h
  have t : (A:ℤ)*sz W^3 > 0 := by positivity
  have x := (le_mul_of_one_le_left (Int.natCast_nonneg d)
    (by omega : 1 ≤ (A:ℤ)*sz W^3)).trans_lt w
  have e : d < q^2 := by exact_mod_cast x
  have qp : 0 < q := Nat.pos_of_ne_zero (by intro he; simp [he] at e)
  refine ⟨(le_mul_of_one_le_right t.le (by omega)).trans_lt w,?_⟩
  rw [show q^3 = q*q^2 by ring]
  exact Nat.mul_lt_mul_of_pos_left e qp

theorem unscale (f : Profile M P)
    (h : along P (q*d) ((b:ℤ) • W)) (dp : 0 < d) (l : d ∣ b)
    (qp : 0 < q) (c : q.Coprime (b/d)) : along P q W := by
  have g : along P q (((b/d:ℕ):ℤ) • W) := by
    apply lowered f (b:=d) _ dp qp
    rw [←mul_smul,←Nat.cast_mul,Nat.mul_div_cancel' l]
    exact h
  have v : along P 1 W := fun _ _ => by simp
  rw [←one_mul q] at g ⊢
  exact cancel f g v (by decide) qp (by rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]; exact c)

#print axioms gain
#print axioms unscale

end
end ThreeCubesResearch.LB
