import ScaledDenominatorCriterion
import SquarefreeAlmostPrimeCubics
import SquarefreeMertensReference

/-! Exact prescribed denominator factors with a rough squarefree cofactor of
at most 42 prime divisors in any invertible residue class. -/
namespace ThreeCubesResearch.BoundedScaledDenominators
open PrimeDenominatorForms ScaledTargetDenominators ScaledDenominatorCriterion

def FewFactors (q : ℕ) : Prop := Squarefree q ∧ q.primeFactors.card ≤ 42

theorem grid : PositiveSquarefreeClass.GridValues FewFactors := by
  intro a b c d ha cop irr M U V um vm unit L
  obtain ⟨u,v,hu,_,ru,rv,cp,_,sq,rough,count⟩ :=
    SquarefreeBonferroni.grid_forty_two SquarefreeMertensBlocks.classical_mertens
      a b c d ha cop irr M U V um vm unit L
  exact ⟨u,v,hu,ru,rv,cp,⟨sq,count⟩,rough⟩

theorem positive {a b c d : ℤ} (ha : a≠0) (cop : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) (M : ℕ) (pos : 0<M) (s t : ℤ)
    (unit : IsCoprime (M:ℤ) (form a b c d s t)) (L : ℕ) :
    ∃ x y : ℤ, (x:ZMod M)=s ∧ (y:ZMod M)=t ∧ IsCoprime x y ∧
      (L:ℤ)<form a b c d x y ∧ FewFactors (form a b c d x y).natAbs ∧
      ∀ p : ℕ, p.Prime → p≤L → ¬(p:ℤ)∣form a b c d x y :=
  PositiveSquarefreeClass.from_grid FewFactors grid ha cop irr M pos s t unit L

private theorem source : Source FewFactors := by
  intro a b c d an cop irr N pos unit K
  obtain ⟨u,v,uc,vc,prim,big,kind,avoid⟩ := positive
    an cop irr N pos 1 0 (by simpa [form] using unit) K
  let w := form a b c d u v
  have wn : (w.natAbs:ℤ)=w := (Int.natCast_natAbs w).trans (abs_of_pos (by dsimp [w];omega))
  have large : K<w.natAbs := by exact_mod_cast (show (K:ℤ)<w.natAbs by rwa [wn])
  refine ⟨w.natAbs,u,v,large,kind,by simpa using uc,by simpa using vc,prim,wn.symm,?_⟩
  intro p hp dv
  by_contra! small
  exact avoid p hp small (Int.natCast_dvd.mpr dv)

theorem exact_iff (n : ℤ) (D M : ℕ) (dp : 0<D) (mp : 0<M) (r : ℤ)
    (unit : IsCoprime (M:ℤ) r) (L : ℕ) (large : 3≤L) :
    Result FewFactors n D M r L ↔ 3∣D ∨ Admissible n := by
  refine ⟨fun points => (scaled n D).mp (necessary large points),fun h => ?_⟩
  apply construct FewFactors source _ n D M dp mp r unit ((scaled n D).mpr h) L
  intro p hp
  exact ⟨hp.squarefree,by rw [hp.primeFactors,Finset.card_singleton]; decide⟩

#print axioms grid
#print axioms positive
#print axioms exact_iff
end ThreeCubesResearch.BoundedScaledDenominators
