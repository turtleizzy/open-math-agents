import CubicClusterValues
import CubicDenominatorGaps

/-! Arbitrarily many exact denominators for the same target can be chosen in
one interval of cube-root width. Their pairwise coprimality persists under
arbitrary finite exclusions. -/
namespace ThreeCubesResearch.CubicDenominatorClusters

open CubicPath TangentPencil PrimeDenominatorForms UniformPrimeProgressions SumOfThreeCubes
open CubicDenominatorGaps

/-- The width constant is chosen independently of the prime exclusions. -/
def Clusters (n : ℤ) (h : ℕ) (selected : Fin 3 → Prop) : Prop :=
  ∃ C : ℤ, 0<C ∧ ∀ (M : ℕ), 0<M → ∀ H : ℤ, ∃ D : Fin h → ℤ, Function.Injective D ∧
    (∀ i, max H 1 < D i ∧ IsCoprime (M:ℤ) (D i) ∧ ReducedAt n (D i) selected) ∧
    (Pairwise fun i j => IsCoprime (D i) (D j)) ∧
    ∀ i j, |D i-D j|^3≤C*D i

private theorem from_chart {n : ℤ} (A B C D : Point ℤ) (R : ℤ) (rn : R≠0) (ha : A 3≠0)
    (hc : IsCoprime (A 3) (D 3)) (irr : Irreducible (polynomial (A 3) (B 3) (C 3) (D 3)))
    (on : ∀ u v, On n (atBinary A B C D u v)) (selected : Fin 3 → Prop)
    (bound : ∀ u v k : ℤ, IsCoprime u v → k∣atBinary A B C D u v 3 →
      ∀ i : Fin 3, selected i → k∣atBinary A B C D u v i.castSucc → k∣R) (h : ℕ) :
    Clusters n h selected := by
  obtain ⟨K,kp,rows⟩ := CubicClusterValues.values ha hc irr h
  refine ⟨K,kp,?_⟩
  intro M mp H
  let L := M*R.natAbs
  have lp : 0<L := Nat.mul_pos mp (Int.natAbs_pos.mpr rn)
  obtain ⟨x,y,ok,dis,gap⟩ := rows L lp H
  let P (i : Fin h) := atBinary A B C D (x i) (y i)
  change (∀ i, IsCoprime (x i) (y i) ∧ IsCoprime (L:ℤ) (P i 3) ∧ max H 1 < |P i 3|) at ok
  change Pairwise fun i j => IsCoprime (P i 3) (P j 3) at dis
  change ∀ i j, abs (|P i 3|-|P j 3|)^3≤K*|P i 3| at gap
  have eqL : (L:ℤ)=(M:ℤ)*|R| := by dsimp [L];push_cast;rfl
  have large (i : Fin h) : 1 < |P i 3| := (le_max_right H 1).trans_lt (ok i).2.2
  have cop : Pairwise fun i j => IsCoprime |P i 3| |P j 3| := fun _ _ h => (dis h).abs_left.abs_right
  refine ⟨fun i => |P i 3|,?_,?_,cop,gap⟩
  · intro i j e
    by_contra ne
    change |P i 3|=|P j 3| at e
    have units := (cop ne).isUnit_of_dvd (show |P i 3| ∣ |P j 3| by rw [e])
    have one := Int.isUnit_iff_abs_eq.mp units
    rw [abs_abs] at one
    have := large i
    omega
  · intro i
    obtain ⟨prim,unit,high⟩ := ok i
    have nz := abs_pos.mp ((show (0:ℤ)<1 by decide).trans (large i))
    exact ⟨high,reduced_of_chart (on (x i) (y i)) nz prim (eqL ▸ unit) (bound (x i) (y i))⟩

theorem all_coordinates {n : ℤ} (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (unrep : ¬IsSumOfThreeCubes n) (h : ℕ) : Clusters n h (fun _ => True) := by
  obtain ⟨A,B,C,D,R,rn,ha,hc,irr,on,bound⟩ := CubicCancellation.bounded_family adm unrep
  exact from_chart A B C D R rn ha hc irr on _ (fun x y k cp dv i _ => bound x y k cp dv i) h

private theorem nonzero {n : ℤ} (hn : n≠0) (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (h : ℕ) :
    ∃ i : Fin 3, Clusters n h (fun j => j=i) := by
  have he : IsCoprime (6*((1:ℕ):ℤ)) (1:ℤ) := isCoprime_one_right
  have centers := centers_of_base UniformProjection.first_base_free n hn adm 1 one_ne_zero 1 he
  have pencil := pencil_from_local_center (r:=(1:ℤ)) one_ne_zero he rfl centers
  obtain ⟨A,B,C,D,i,R,ha,hc,irr,on,_,rn,bound⟩ := pencil
  refine ⟨i,from_chart A B C D R rn ha hc irr on _ ?_ h⟩
  rintro x y k cp dv j rfl
  exact bound x y k cp dv

/-- Every admissible target, including zero. A single coordinate witnesses
all the exact denominators. -/
theorem every_target {n : ℤ} (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (h : ℕ) :
    ∃ i : Fin 3, Clusters n h (fun j => j=i) := by
  by_cases hn : n=0
  · subst n
    obtain ⟨_,C,cp,rows⟩ := nonzero (n:=1) one_ne_zero (by decide) h
    refine ⟨0,C,cp,?_⟩
    intro M mp H
    obtain ⟨D,inj,rep,dis,gap⟩ := rows M mp H
    refine ⟨D,inj,?_,dis,gap⟩
    intro i
    refine ⟨(rep i).1,(rep i).2.1,(rep i).2.2.1,![1,-1,0,D i],?_,rfl,?_⟩
    · change (1:ℤ)^3+(-1)^3+0^3=0*(D i)^3; ring
    · rintro j rfl; exact isCoprime_one_right
  · exact nonzero hn adm h

#print axioms every_target
#print axioms all_coordinates
end ThreeCubesResearch.CubicDenominatorClusters
