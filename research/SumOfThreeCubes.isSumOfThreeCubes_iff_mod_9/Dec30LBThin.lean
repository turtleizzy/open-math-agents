import Dec30LBBall

/-! Collinearity of all short lifts at arbitrarily deep moduli on a given prime. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

variable {n : ℤ} {T : ℕ → Vec}
open DyadicCount RootBarrier

def Thin (n : ℤ) (C q : ℕ) (Z : Vec) : Prop :=
  ∀ X Y U, Ball n C q Z X → Ball n C q Z Y → Ball n C q Z U → cross (Y-X) (U-X) = 0

theorem Two.thin (qp : 0 < q) (qm : q.Coprime (3*n.natAbs))
    (t : Two (gradients T) (216*C) q) : Thin n C q (T q) := by
  obtain ⟨W,V,w,v,i,j,c⟩ := t
  intro X Y U x y u
  have r (L) (h : Ball n C q (T q) L) : cross (L-X) (cross W V) = 0 := by
    apply swap_zero
    rw [MeshContact.cross_nested,in_plane qp qm x h w i,in_plane qp qm x h v j]
    simp
  exact parallel_trans (r Y y) (r U u) c

theorem many_thin (h : Planar) (row : Row n T) (hn : n ≠ 0)
    (e : Sparks (3*n.natAbs) s (gradients T)) (sp : s.Prime)
    (sm : s.Coprime (3*n.natAbs)) (a : active (gradients T) s)
    (c : 0 < C) (k : ℕ) :
    ∃ Q : ℕ, s^k ∣ Q ∧ 0 < Q ∧ Q.Coprime (3*n.natAbs) ∧ Thin n C Q (T Q) := by
  obtain ⟨Q,l,p,g,t⟩ := second h e (profile row hn) sp sm a
    (show 0 < 216*C by positivity) k
  exact ⟨Q,l,p,g,t.thin p g⟩

#print axioms Two.thin
#print axioms many_thin

end
end ThreeCubesResearch.LB
