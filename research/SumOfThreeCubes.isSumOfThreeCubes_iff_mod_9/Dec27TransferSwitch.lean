import Dec27TransferUnitSupply

/-! One primitive norm with a choice of conjugate factors implementing any permitted local rotation. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

open Finset
variable {P M m : ℕ} {b n : ℤ} {U V W : Eis}

theorem Rel.starred (e : Rel n U V) : Rel n (star U) (star V) :=
  ⟨e.1.add (e.2.mul_left (-1)),e.2.neg⟩

def Switch (M m : ℕ) (V U : Eis) : Prop :=
  ∃ W : Eis, W.norm=V.norm ∧ Primitive W ∧ Rel M W V ∧ Rel m (W*U) (V*star U)

theorem Switch.extend (s : Switch M m V U) (h : Primitive W)
    (c : IsCoprime V.norm W.norm) : Switch M m (V*W) U := by
  obtain ⟨X,nx,px,rx,ex⟩ := s
  refine ⟨X*W,by rw [map_mul,map_mul,nx],px.mul h (by rw [nx];exact c),
    rx.mul (Rel.refl W),?_⟩
  rw [mul_right_comm X,mul_right_comm V]
  exact ex.mul (Rel.refl W)

theorem switch_finite (r : Range b P M) (g : Good b P m) (Q : ℕ)
    (s : Finset (ZMod m × ZMod m)) :
    ∃ V : Eis, Good b Q V.norm ∧ Primitive V ∧ ∀ U : Eis, IsCoprime (m:ℤ) U.norm →
      tag m U∈s → Switch M m V U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simpa using Good.one b Q,Primitive.one,fun _ _ h => (notMem_empty _ h).elim⟩
  | @insert t s _ ih =>
    obtain ⟨V,hv,pv,f⟩ := ih
    by_cases h : ∃ U : Eis, IsCoprime (m:ℤ) U.norm ∧ tag m U=t
    · obtain ⟨T,cT,eT⟩ := h
      obtain ⟨W,hw,pw,wM,wm⟩ := unit_supply r g cT (max Q V.norm.natAbs)
      have cp := hw.separate hv.pos.ne' (le_max_right ..)
      refine ⟨V*W,by rw [map_mul];exact hv.mul (hw.weaken (le_max_left ..)),pv.mul pw cp,?_⟩
      intro U cU mem
      rcases mem_insert.mp mem with he|hs
      · have e := wm.trans (same (eT.trans he.symm))
        have rel : Rel m (star W*U) (W*star U) := by
          rw [mul_comm (star W)]
          exact e.symm.mul e.starred
        refine ⟨V*star W,by rw [map_mul,map_mul,QuadraticAlgebra.norm_star],
          pv.mul pw.conj (by rw [QuadraticAlgebra.norm_star];exact cp),
          (Rel.refl V).mul (wM.conj.trans wM.symm),?_⟩
        rw [mul_assoc,mul_assoc]
        exact (Rel.refl V).mul rel
      exact (f U cU hs).extend pw cp
    exact ⟨V,hv,pv,fun U cU mem => f U cU
      ((mem_insert.mp mem).resolve_left (fun he => h ⟨U,cU,he⟩))⟩

theorem switches (r : Range b P M) (g : Good b P m) (Q : ℕ) :
    ∃ V : Eis, Good b Q V.norm ∧ Primitive V ∧ ∀ U : Eis, IsCoprime (m:ℤ) U.norm →
      Switch M m V U := by
  have : NeZero m := ⟨by have := g.pos;omega⟩
  obtain ⟨V,hv,pv,f⟩ := switch_finite r g Q univ
  exact ⟨V,hv,pv,fun U cu => f U cu (mem_univ _)⟩

#print axioms switches

end ThreeCubesResearch.ResidualTransfer
