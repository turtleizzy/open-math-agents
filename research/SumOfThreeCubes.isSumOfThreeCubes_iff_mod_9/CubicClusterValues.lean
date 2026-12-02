import CubicClusterProgressions
import CubicClusterSize

/-! Arbitrarily long clusters of pairwise coprime primitive values of a
binary cubic. The width is at most a constant times the cube root of
its least absolute value, uniformly in all finite prime exclusions. -/
namespace ThreeCubesResearch.CubicClusterValues

open SquarefreeCubicSector SquarefreeCubicSeparation CubicClusterRows PrimeDenominatorForms

theorem values {a b c d : ℤ} (ha : a≠0) (hc : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) (h : ℕ) :
    ∃ C : ℤ, 0<C ∧ ∀ (M : ℕ), 0<M → ∀ H : ℤ, ∃ x y : Fin h → ℤ,
      let D := fun i => form a b c d (x i) (y i)
      (∀ i, IsCoprime (x i) (y i) ∧ IsCoprime (M:ℤ) (D i) ∧ max H 1 < |D i|) ∧
      (Pairwise fun i j => IsCoprime (D i) (D j)) ∧
      ∀ i j, abs (|D i|-|D j|)^3≤C*|D i| := by
  obtain ⟨r,s,t,inj,side,localUnit⟩ := CubicClusterSieve.choose_rows (b:=b) (c:=c) ha hc h
  let F (i : Fin h) := row a b c d r s (t i)
  obtain ⟨C,N,cp,np,width⟩ := CubicClusterSize.cluster F ha (fun _ => lead ..) (fun _ => second ..)
  refine ⟨C,cp,?_⟩
  intro M mp H
  let L := max N (2*max H 1+1)
  obtain ⟨k,kl,prim,unit,dis⟩ := CubicClusterProgressions.choose ha
    (CubicGapOrbit.of_irreducible ha irr) inj side localUnit mp L
  have kn := (le_max_left N (2*max H 1+1)).trans (le_of_lt kl)
  have kk := (le_max_right N (2*max H 1+1)).trans (le_of_lt kl)
  have kp : 1≤k := by omega
  have k3 : k≤k^3 := by
    have h₂ := mul_nonneg (show 0≤k by omega) (show 0≤k-1 by omega)
    have h₃ := mul_nonneg (sq_nonneg k) (show 0≤k-1 by omega)
    nlinarith
  obtain ⟨size,gap⟩ := width k kn
  let x (i : Fin h) := k+(r+b*t i)
  let y (i : Fin h) := s-3*a*t i
  have eqn (i : Fin h) : evaluate (F i) k 1=form a b c d (x i) (y i) := by
    simp [F,value,x,y]
  refine ⟨x,y,?_,?_,?_⟩
  · intro i
    have si := size i
    rw [eqn] at si
    refine ⟨prim i,?_,?_⟩
    · simpa only [←eqn] using unit i
    · change max H 1 < |form a b c d (x i) (y i)|
      omega
  · intro i j ne
    simp only [←eqn]; exact dis ne
  · intro i j
    simp only [←eqn]; exact gap i j

#print axioms values
end ThreeCubesResearch.CubicClusterValues
