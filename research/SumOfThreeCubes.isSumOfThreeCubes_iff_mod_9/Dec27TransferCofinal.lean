import Dec27TransferFixed

/-! Cofactors chosen independently of future factors on the norm side. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

open Finset
variable {P M : ℕ} {b d J K Y : ℤ} {B C : Eis}

/-- Fix a cofactor first. It is then possible to require divisibility
by any eligible Eisenstein factor, however large. -/
def Cofinal (b : ℤ) (P M : ℕ) (d : ℤ) : Prop :=
  ∀ B : Eis, Good b P B.norm → ∀ L : ℤ, ∃ Y : ℤ, L<Y ∧
    ∃ C : Eis, B∣C ∧ Marked b P M Y d C

theorem Supply.cofinal (s : Supply b P M K) (r : Range b P M) (h : Level b)
    (hj : Good b P J) :
    ∃ d : ℤ, J∣d ∧ d∣J*K ∧ Good b P d ∧ Cofinal b P M d := by
  classical
  let I := ↥(Finset.Icc 1 (J*K))
  let ok (d : ℤ) := J∣d ∧ d∣J*K ∧ Good b P d
  by_contra hn
  have bad (i : I) : ∃ B : Eis, Good b P B.norm ∧
      (ok i.val → ¬ ∀ L : ℤ, ∃ Y : ℤ, L<Y ∧ ∃ C : Eis, B∣C ∧ Marked b P M Y i.val C) := by
    by_cases hi : ok i.val
    · have nn : ¬ Cofinal b P M i.val :=
        fun a => hn ⟨i.val,hi.1,hi.2.1,hi.2.2,a⟩
      unfold Cofinal at nn
      by_contra hx
      exact nn (fun B hb => by
        by_contra hc
        exact hx ⟨B,hb,fun _ => hc⟩)
    exact ⟨1,by rw [map_one];exact Good.one _ _,fun hv => (hi hv).elim⟩
  choose B hb hbad using bad
  have g : Good b P (∏ i, B i).norm := by
    rw [map_prod]
    exact Finset.prod_induction _ (Good b P) (fun _ _ => Good.mul)
      (Good.one _ _) (fun i _ => hb i)
  obtain ⟨d,u,v,hd,w⟩ := s.unbounded r h hj g
  let i : I := ⟨d,Finset.mem_Icc.mpr ⟨by have := hd.pos;omega,Int.le_of_dvd (hj.mul s.good).pos v⟩⟩
  apply hbad i ⟨u,v,hd⟩
  intro L
  obtain ⟨Y,hy,C,hC,hw⟩ := w L
  exact ⟨Y,hy,C,(Finset.dvd_prod_of_mem B (mem_univ i)).trans hC,hw⟩

theorem cofinal (r : Range b P M) (h : Level b) :
    ∃ d : ℤ, Good b P d ∧ Cofinal b P M d := by
  obtain ⟨K,s⟩ := supply r
  obtain ⟨d,_,_,hd,w⟩ := s.cofinal r h (Good.one _ _)
  exact ⟨d,hd,w⟩

#print axioms cofinal

end ThreeCubesResearch.ResidualTransfer
