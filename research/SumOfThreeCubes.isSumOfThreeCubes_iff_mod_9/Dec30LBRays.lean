import Dec30LBPaired
import Dec29FXMeshFamily

/-! An irrational direction excludes any fixed collection of rational rays at finite precision. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

def active (P : ℕ → Vec) (p : ℕ) := ∀ W, W ≠ 0 → ∃ k : ℕ, ¬ along P (p^k) W

def indivisible (W : Vec) := ∃ X, dot X W = 1

theorem parallel (f : Profile M P) (h : 0 < q) (e : q.Coprime M)
    (u : along P q U) (v : along P q V) : near q U V := by
  obtain ⟨L,g⟩ := f.unit q h e
  have s (i) : dot L U * P q i ≡ U i [ZMOD (q:ℤ)] := Int.modEq_iff_dvd.mpr
    (near.multiple u g i)
  have t (i) : dot L V * P q i ≡ V i [ZMOD (q:ℤ)] := Int.modEq_iff_dvd.mpr
    (near.multiple v g i)
  intro i j
  apply Int.modEq_iff_dvd.mp
  apply ((s j).mul (t i)).symm.trans
  rw [show dot L U * P q j * (dot L V * P q i) = dot L U * P q i * (dot L V * P q j) by ring]
  exact (s i).mul (t j)

theorem exact_ray (f : Profile M P) (h : p.Prime) (e : p.Coprime M)
    (u : ∀ k : ℕ, along P (p^k) U) (v : ∀ k : ℕ, along P (p^k) V) :
    cross U V = 0 := by
  have a (i j) : U i*V j-U j*V i = 0 := by
    let m := (U i*V j-U j*V i).natAbs
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (parallel f (pow_pos h.pos m) (e.pow_left m) (u m) (v m) i j)
    rw [Int.natAbs_natCast]
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left h.two_le m)
  ext i
  fin_cases i
  · exact a 1 2
  · exact a 2 0
  exact a 0 1

theorem excludes (f : Profile M P) (h : p.Prime) (e : p.Coprime M) (a : active P s) :
    ∃ k : ℕ, ∀ W, indivisible W → along P (s^k) W → ∃ j : ℕ, ¬ along P (p^j) W := by
  by_contra! w
  obtain ⟨U,⟨X,x⟩,_,u⟩ := w 0
  obtain ⟨j,fj⟩ := a U (MeshContact.dot_ne x)
  obtain ⟨V,⟨Y,y⟩,v,t⟩ := w j
  apply fj
  rw [MeshContact.primitive_multiple y (exact_ray f h e u t)]
  exact v.mul _

#print axioms excludes

end
end ThreeCubesResearch.LB
