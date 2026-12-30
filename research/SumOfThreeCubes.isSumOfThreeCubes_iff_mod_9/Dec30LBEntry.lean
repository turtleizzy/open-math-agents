import Dec30LBPrimitive

/-! Starting arbitrarily deep on a specified prime by the dimension-three input. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}


/-- A finite approximation input in dimension three, at pure powers of s. -/
def Sparks (M s : ℕ) (P : ℕ → Vec) : Prop :=
  ∀ A E : ℕ, 0 < A → 0 < E → E.Coprime s → ∃ B : ℕ,
    ∀ h : ℕ, ∃ b : ℕ, 0 < b ∧ b ≤ B ∧ b.Coprime (M*E) ∧
      ∃ X : Vec, X ≠ 0 ∧ along P (s^h*b) X ∧ tight A (s^h*b) X

theorem Sparks.initial (e : Sparks M s P) (f : Profile M P)
    (sp : s.Prime) (sm : s.Coprime M) (ep : 0 < r) (es : r.Coprime s)
    (pa : 0 < A) (k : ℕ) :
    ∃ q : ℕ, ∃ W, 0 < q ∧ q.Coprime (M*r) ∧ s^k ∣ q ∧
      indivisible W ∧ along P q W ∧ tight A q W := by
  obtain ⟨B,u⟩ := e A r pa ep es
  let h := (s^k*B)^3
  obtain ⟨b,p,l,c,X,n,w,x⟩ := u h
  have a := sp.pos
  obtain ⟨q,W,d,g,y,t,z⟩ := primitive f pa (by positivity) n w x
  have j : (s^k*b)^3 < q^3 := calc
    _ ≤ h := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ l) _
    _ ≤ s^h := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left sp.two_le _)
    _ ≤ s^h*b := Nat.le_mul_of_pos_right _ p
    _ < _ := g
  have m := (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _)
    (by decide : 3 ≠ (0:ℕ))).mp j
  exact ⟨q,W,Nat.pos_of_dvd_of_pos d (by positivity),
    (((sm.mul_right es.symm).pow_left h).mul_left c).of_dvd_left d,
    deep sp p d m,y,t,z⟩

#print axioms Sparks.initial

end
end ThreeCubesResearch.LB
