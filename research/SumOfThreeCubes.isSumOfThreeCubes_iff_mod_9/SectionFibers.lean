import SectionExpressions

/-! Finite-field fiber certificates for common zeros of two expressions.
The certificates bound the exceptional parameter pairs in characteristic
zero, including pairs with nonrational coordinates. -/

namespace ThreeCubesResearch.SectionFibers

open Polynomial PolynomialFiberCheck SectionExpressions CurveSpecialization

abbrev F := ZMod 101
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private noncomputable def rep {R : Type*} [CommRing R] (second : Bool) (e : Expr) : R[X][X] :=
  if second then e.value (C X) X else e.value X (C X)

private def bound (second : Bool) (e : Expr) :=
  if second then e.degreeBound 0 1 else e.degreeBound 1 0

private def slice (second : Bool) (s : F) (e : Expr) : List F :=
  if second then e.dense [s] [0,1] else e.dense [0,1] [s]

private theorem rep_degree {R : Type*} [CommRing R] (second : Bool) (e : Expr) :
    (rep (R:=R) second e).natDegree ≤ bound second e := by
  cases second <;> simp only [rep,bound,ite_true,ite_false,Bool.false_eq_true]
  · exact e.degree_le _ _ natDegree_X_le (by simp)
  · exact e.degree_le _ _ (by simp) natDegree_X_le

private theorem map_slice (second : Bool) (s : F) (e : Expr) :
    (rep (R:=ℤ) second e).map (eval₂RingHom (Int.castRingHom F) s) =
      asPoly (slice second s e) := by
  cases second <;> simp only [rep,slice,ite_true,ite_false,Bool.false_eq_true,Expr.asPoly_dense]
  all_goals
    rw [← coe_mapRingHom]
    rw [Expr.map_value]
    simp [asPoly]

private theorem map_rep {K : Type*} [Field K] (second : Bool) (e : Expr) :
    (rep (R:=ℤ) second e).map (mapRingHom (Int.castRingHom K)) = rep (R:=K) second e := by
  cases second <;> simp only [rep,ite_true,ite_false,Bool.false_eq_true]
  all_goals
    rw [← coe_mapRingHom,Expr.map_value]
    simp

private def degreeTest (second : Bool) (s : F) (e : Expr) :=
  decide ((slice second s e)[bound second e]?.getD 0 ≠ 0)

def fiberCheck (second : Bool) (s : F) (f g : Expr) : Bool :=
  degreeTest second s f && degreeTest second s g &&
    decide (bound second f ≠ 0 ∨ bound second g ≠ 0) &&
    check 800 (trim (slice second s f)) (trim (slice second s g))

private theorem checked {f g : Expr} {second : Bool} {s : F}
    (h : fiberCheck second s f g=true) {K : Type*} [Field K] [CharZero K] :
    (bound second f ≠ 0 ∨ bound second g ≠ 0) ∧
    (rep (R:=K) second f).resultant (rep second g) (bound second f) (bound second g)≠0 := by
  simp only [fiberCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hg⟩,hpos⟩,hcop⟩ := h
  refine ⟨hpos,?_⟩
  let φ := eval₂RingHom (Int.castRingHom F) s
  have deg (e : Expr) (he : degreeTest second s e=true) :
      ((rep (R:=ℤ) second e).map φ).natDegree=bound second e := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans (rep_degree second e))
    rw [show (rep (R:=ℤ) second e).map φ = _ from map_slice second s e,coeff_asPoly]
    simpa [degreeTest] using he
  have hbase : (rep (R:=ℤ) second f).resultant (rep second g) (bound second f) (bound second g)≠0 := by
    apply nonzero_resultant φ _ _ (deg f hf) (deg g hg)
    rw [show (rep (R:=ℤ) second f).map φ = _ from map_slice second s f,
      show (rep (R:=ℤ) second g).map φ = _ from map_slice second s g]
    simpa [asPoly_trim] using coprime_of_check 800 _ _ hcop
  let ψ := mapRingHom (Int.castRingHom K)
  have hi : Function.Injective ψ := map_injective _ Int.cast_injective
  rw [← map_rep (K:=K) second f,← map_rep (K:=K) second g,resultant_map_map]
  exact fun eq => hbase (hi (eq.trans (map_zero ψ).symm))

private theorem eval_rep {K : Type*} [Field K] (second : Bool) (x y : K) (e : Expr) :
    ((rep (R:=K) second e).map (evalRingHom x)).eval y =
      if second then e.value x y else e.value y x := by
  cases second <;> simp only [rep,ite_true,ite_false,Bool.false_eq_true]
  all_goals
    rw [← coe_mapRingHom,Expr.map_value]
    change (evalRingHom y) _ = _
    rw [Expr.map_value]
    simp

theorem finite_common {K : Type*} [Field K] [CharZero K] (f g : Expr)
    (h : ∀ second : Bool, ∃ s : F, fiberCheck second s f g=true) :
    {w : K × K | f.value w.1 w.2=0 ∧ g.value w.1 w.2=0}.Finite := by
  apply finite_pairs
  · obtain ⟨s,hs⟩ := h true
    obtain ⟨hp,hn⟩ := checked (K:=K) hs
    simpa [eval_rep] using finite_projection (rep (R:=K) true f) (rep true g)
      (rep_degree true f) (rep_degree true g) hp hn
  · obtain ⟨s,hs⟩ := h false
    obtain ⟨hp,hn⟩ := checked (K:=K) hs
    simpa [eval_rep] using finite_projection (rep (R:=K) false f) (rep false g)
      (rep_degree false f) (rep_degree false g) hp hn

end ThreeCubesResearch.SectionFibers
