import Dec30QCBandSpots

/-! Infinitely many simultaneous strips have rank at most one over any finite active support. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Sparse (T : ℕ → Vec) (S : Finset ℕ) (a : ℕ) :=
  ∀ q r U V, Spot T S a q U → Spot T S a r V → cross U V=0

theorem pair_of_dense (e : ¬ Sparse T S a) :
    ∃ q r U V, Spot T S a q U ∧ Spot T S a r V ∧ cross U V ≠ 0 := by
  unfold Sparse at e
  push Not at e
  exact e

theorem common_plane (g : 32 ≤ a) (l : ∀ b, a ≤ b → Patch.Flat T (b^2))
    (e : ∀ b, a ≤ b → ¬ Sparse T S b) :
    ∃ N : Vec, N ≠ 0 ∧ ∀ b, a ≤ b → ∀ q v, Spot T S b q v → dot N v=0 := by
  obtain ⟨q,r,U,V,x,y,z⟩ := pair_of_dense (e a le_rfl)
  refine ⟨cross U V,z,?_⟩
  intro b s
  induction b, s using Nat.le_induction with
  | base =>
    intro m W w
    exact (l a le_rfl (x.wave g le_rfl (by omega)) (y.wave g le_rfl (by omega))
      (w.wave g le_rfl (by omega))).1
  | succ b s ih =>
    intro m W w
    obtain ⟨i,j,P,R,p,t,k⟩ := pair_of_dense (e b s)
    have d := g.trans s
    exact in_span k (l b s (p.wave d le_rfl (by omega)) (t.wave d le_rfl (by omega))
      (w.wave d (by omega) le_rfl)).1 (ih _ _ p) (ih _ _ t)

theorem sparse (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (a : ℕ) : ∃ b, a ≤ b ∧ Sparse T S b := by
  by_contra! bad
  have nc (z : ℤ) : z^3 ≠ n := fun e => no ⟨z,0,0,by simp [e]⟩
  obtain ⟨b,h⟩ := eventually_atTop.1 ((Patch.rank row s no).and
    ((eventually_ge_atTop 32).and (eventually_ge_atTop a)))
  have l (c : ℕ) (g : b ≤ c) : Patch.Flat T (c^2) :=
    (h _ (g.trans (le_self_pow₀ (by have := (h c g).2.1;omega) (by decide)))).1
  obtain ⟨N,z,t⟩ := common_plane (h b le_rfl).2.1 l (fun c e => bad c (h c e).2.2)
  obtain ⟨K,k,g⟩ := plane_cap row s nc f z
  let m := max b (K^3).natAbs
  have w : b ≤ m := le_max_left _ _
  obtain ⟨q,_,U,_,u,_,_⟩ := pair_of_dense (bad m (h m w).2.2)
  obtain ⟨x,y,d⟩ := dot_mod u.line (t _ w _ _ u)
  have lo := (h m w).2.1
  have j := plane_fit u (by omega) k (bound_mod u.nz k (g _ _ u.support y) d)
  have r : (K^3).natAbs ≤ m := le_max_right _ _
  omega

#print axioms common_plane
#print axioms sparse
end
end Band

end ThreeCubesResearch.QC
