import CubicGapSeeds
import SquarefreeDenominatorProgressions

/-! Arbitrarily large coprime exact denominators at a fixed positive distance
on every admissible three-cube surface. -/
namespace ThreeCubesResearch.CubicDenominatorGaps

open CubicGapDirections CubicGapOrbit CubicGapReturn CubicGapInitial CubicGapSeeds
open CubicPath TangentPencil PrimeDenominatorForms UniformPrimeProgressions SumOfThreeCubes

/-- A gap may depend on the cubic and the modulus. Both parameter pairs are
primitive and the values are coprime to the modulus and to each other. -/
theorem cubic_values {a b c d : ℤ} (ha : a≠0) (hc : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) {M : ℕ} (hm : 0<M) :
    ∃ K : ℤ, 0<K ∧ ∀ H : ℤ, ∃ x y u v : ℤ,
      let D := form a b c d x y
      let E := form a b c d u v
      IsCoprime x y ∧ IsCoprime u v ∧ IsCoprime D E ∧ IsCoprime (M:ℤ) D ∧
        IsCoprime (M:ℤ) E ∧ H < |D| ∧ H < |E| ∧ abs (|D|-|E|)=K := by
  have nf := of_irreducible ha irr
  have hd : BinaryCubicValues.discriminant a b c d≠0 :=
    GoodPrimeProgressions.discriminant_ne_zero (f:=![a,b,c,d]) ha irr
  obtain ⟨base⟩ := initial hc nf hm
  have hM : 0<(M:ℤ) := by exact_mod_cast hm
  obtain ⟨p⟩ := prepare nf hd hM base
  let e := polar a b c d p.s p.t p.u p.v+form a b c d p.s p.t
  have ep : 0 < |e| := abs_pos.mpr p.gap
  refine ⟨2*|e|,by positivity,?_⟩
  intro H
  obtain ⟨x,y,rx,ry,pair,hd₁,hd₂,gap⟩ := recur nf p.positive p.nonsquare p.mid_nonzero p.pair
    p.content p.gap hM H
  have plus := form_congr a b c d (rx.add_right p.s) (ry.add_right p.t)
  have minus := form_congr a b c d (rx.sub_right p.s) (ry.sub_right p.t)
  exact ⟨x+p.s,y+p.t,x-p.s,y-p.t,pair.1,pair.2.1,pair.2.2,
    CubicValueCRT.transfer_coprime p.plus_unit plus.dvd,
    CubicValueCRT.transfer_coprime p.minus_unit minus.dvd,hd₁,hd₂,gap⟩

/-- A point on the specified three-cube surface for which all the selected
affine coordinates have individually reduced denominator `D`. -/
def ReducedAt (n D : ℤ) (selected : Fin 3 → Prop) : Prop :=
  0<D ∧ ∃ P : Point ℤ, On n P ∧ P 3=D ∧ ∀ i, selected i → IsCoprime D (P i.castSucc)

def BoundedGaps (n : ℤ) (M : ℕ) (selected : Fin 3 → Prop) : Prop :=
  ∃ K : ℤ, 0<K ∧ ∀ H : ℤ, ∃ D E : ℤ, H<D ∧ H<E ∧ |D-E|=K ∧ IsCoprime D E ∧
    IsCoprime (M:ℤ) D ∧ IsCoprime (M:ℤ) E ∧ ReducedAt n D selected ∧ ReducedAt n E selected

private theorem positive_point {n : ℤ} {P : Point ℤ} (on : On n P) (nz : P 3≠0)
    {selected : Fin 3 → Prop} (red : ∀ i, selected i → IsCoprime (P 3) (P i.castSucc)) :
    ReducedAt n |P 3| selected := by
  refine ⟨abs_pos.mpr nz,?_⟩
  rcases le_or_gt 0 (P 3) with h|h
  · exact ⟨P,on,(abs_of_nonneg h).symm,fun i hi => (red i hi).abs_left⟩
  · rw [abs_of_neg h]
    refine ⟨fun i => -P i,?_,rfl,fun i hi => (red i hi).neg_left.neg_right⟩
    dsimp [On] at on ⊢
    linear_combination -on

/-- A resultant bound turns a primitive parameter with unit denominator
modulo the resultant into an exact reduced point in every selected coordinate. -/
theorem reduced_of_chart {n R m x y : ℤ} {P : Point ℤ} {selected : Fin 3 → Prop}
    (on : On n P) (nz : P 3≠0) (prim : IsCoprime x y)
    (unit : IsCoprime (m*|R|) (P 3))
    (bound : ∀ k : ℤ, IsCoprime x y → k∣P 3 → ∀ i : Fin 3, selected i → k∣P i.castSucc → k∣R) :
    IsCoprime m |P 3| ∧ ReducedAt n |P 3| selected := by
  refine ⟨unit.of_mul_left_left.abs_right,positive_point on nz ?_⟩
  intro i hi
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro p hp pd pn
  have d₁ := Int.natCast_dvd.mpr pd
  have pr := bound p prim d₁ i hi (Int.natCast_dvd.mpr pn)
  have rcp : IsCoprime R (P 3) := (IsCoprime.abs_left_iff ..).mp unit.of_mul_left_right
  exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp) : Prime (p:ℤ)).not_isUnit
    (rcp.isUnit_of_dvd' pr d₁)

private theorem from_chart {n : ℤ} (A B C D : Point ℤ) (R : ℤ) (rn : R≠0) (ha : A 3≠0)
    (hc : IsCoprime (A 3) (D 3)) (irr : Irreducible (polynomial (A 3) (B 3) (C 3) (D 3)))
    (on : ∀ u v, On n (atBinary A B C D u v)) (selected : Fin 3 → Prop)
    (bound : ∀ u v k : ℤ, IsCoprime u v → k∣atBinary A B C D u v 3 →
      ∀ i : Fin 3, selected i → k∣atBinary A B C D u v i.castSucc → k∣R) {M : ℕ} (hm : 0<M) :
    BoundedGaps n M selected := by
  let L := M*R.natAbs
  have lp : 0<L := Nat.mul_pos hm (Int.natAbs_pos.mpr rn)
  obtain ⟨K,kp,values⟩ := cubic_values ha hc irr lp
  refine ⟨K,kp,?_⟩
  intro H
  obtain ⟨x,y,u,v,hxy,huv,dis,lx,lu,gx,gu,gap⟩ := values (max H 0)
  let W := atBinary A B C D
  have eqL : (L:ℤ)=(M:ℤ)*|R| := by dsimp [L]; push_cast; rfl
  have get {x y : ℤ} (prim : IsCoprime x y) (unit : IsCoprime (L:ℤ) (W x y 3))
      (nz : W x y 3≠0) : IsCoprime (M:ℤ) |W x y 3| ∧ ReducedAt n |W x y 3| selected :=
    reduced_of_chart (on x y) nz prim (eqL ▸ unit) (bound x y)
  change max H 0 < |W x y 3| at gx
  change max H 0 < |W u v 3| at gu
  have ⟨dx,rx⟩ := get hxy lx (abs_pos.mp ((le_max_right ..).trans_lt gx))
  have ⟨du,ru⟩ := get huv lu (abs_pos.mp ((le_max_right ..).trans_lt gu))
  exact ⟨|W x y 3|,|W u v 3|,(le_max_left ..).trans_lt gx,(le_max_left ..).trans_lt gu,
    gap,dis.abs_left.abs_right,dx,du,rx,ru⟩

/-- At a hypothetical counterexample, all three affine fractions of each
constructed point are individually reduced. -/
theorem all_coordinates {n : ℤ} (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (unrep : ¬IsSumOfThreeCubes n) {M : ℕ} (hm : 0<M) : BoundedGaps n M (fun _ => True) := by
  obtain ⟨A,B,C,D,R,rn,ha,hc,irr,on,bound⟩ := CubicCancellation.bounded_family adm unrep
  exact from_chart A B C D R rn ha hc irr on _ (fun x y k cp dv i _ => bound x y k cp dv i) hm

/-- Every admissible integer, including zero, has arbitrarily large pairs of
coprime exact denominators a fixed positive distance apart, both coprime to
any previously chosen modulus. One coordinate witnesses both exact denominators. -/
theorem every_target {n : ℤ} (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) {M : ℕ} (hm : 0<M) :
    ∃ i : Fin 3, BoundedGaps n M (fun j => j=i) := by
  by_cases hn : n=0
  · subst n
    have mp : 0<(M:ℤ) := by exact_mod_cast hm
    refine ⟨0,(M:ℤ),mp,?_⟩
    intro H
    let k := |H|+1
    let D := (M:ℤ)*k+1
    let E := D+M
    have kp : 0<k := by dsimp [k]; positivity
    have dp : 0<D := by dsimp [D]; positivity
    have ep : 0<E := add_pos dp mp
    have lb : H<D := by
      have := mul_le_mul_of_nonneg_right (show 1≤(M:ℤ) by omega) kp.le
      dsimp [D,k] at *; linarith [le_abs_self H]
    have red (a : ℤ) (pos : 0<a) : ReducedAt 0 a (fun j => j=0) := by
      refine ⟨pos,![1,-1,0,a],?_,rfl,?_⟩
      · change (1:ℤ)^3+(-1)^3+0^3=0*a^3; ring
      · rintro j rfl; exact isCoprime_one_right
    refine ⟨D,E,lb,by dsimp [E]; omega,?_,?_,?_,?_,red D dp,red E ep⟩
    · rw [show D-E= -(M:ℤ) by dsimp [E]; ring,abs_neg,abs_of_pos mp]
    · exact ⟨1+k,-k,by dsimp [E,D]; ring⟩
    · exact ⟨-k,1,by dsimp [D]; ring⟩
    · exact ⟨-(k+1),1,by dsimp [E,D]; ring⟩
  · have he : IsCoprime (6*((1:ℕ):ℤ)) (1:ℤ) := isCoprime_one_right
    have centers := centers_of_base UniformProjection.first_base_free n hn adm 1 one_ne_zero 1 he
    have pencil := pencil_from_local_center (r:=(1:ℤ)) one_ne_zero he rfl centers
    obtain ⟨A,B,C,D,i,R,ha,hc,irr,on,_,rn,bound⟩ := pencil
    refine ⟨i,from_chart A B C D R rn ha hc irr on _ ?_ hm⟩
    rintro x y k cp dv j rfl
    exact bound x y k cp dv

#print axioms cubic_values
#print axioms every_target
#print axioms all_coordinates
end ThreeCubesResearch.CubicDenominatorGaps
