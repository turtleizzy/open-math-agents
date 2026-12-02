import SquarefreeCubicSlopeExceptional

/-! All exceptional root lattices up to the cofactor bound are negligible.
For side t^7000, radius t^6600 and primes below t^13001, their combined
primitive population is at most 13001·81 times the square area divided by t². -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicBadLines
open Finset PrimeDenominatorForms SquarefreeCubicSlopeExceptional SquarefreeCubicSlopeLattices
  HBMTranslatedShortLines
open scoped Classical

def population (X : ℕ) (i : ℕ×ℕ) := ((SquarefreeCubicSpacing.box X).filter fun z =>
  z.1.Coprime z.2 ∧ (z.1:ZMod i.1)=(i.2:ZMod i.1)*z.2).card

theorem short_cover (i : ℕ×ℕ) (hp : i.1.Prime) {R : ℕ} (le : i.1≤R) : Covers i R := by
  let : Fact i.1.Prime := ⟨hp⟩
  intro s
  refine ⟨((s.val:ℤ),0),?_,?_,by simp⟩
  · simp [residue]
  · rw [abs_of_nonneg (by positivity : (0:ℤ)≤ s.val)]
    exact_mod_cast s.val_lt.le.trans le

theorem band {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    (t k : ℕ) (two : 2≤t) (coef : coeffSize a b c d ≤ t) (lo : 6600≤k) (hi : k≤13000)
    (L : Finset (ℕ×ℕ)) (roots : ∀ i∈L,RootLine a b c d i)
    (lower : ∀ i∈L,t^k≤ i.1) (upper : ∀ i∈L,i.1≤t^(k+1)) :
    (∑ i∈badLines L (t^6600),population (t^7000) i)*t^2≤81*(t^7000)^2 := by
  let Q := t^k
  let h := k+2-6600
  let T := t^h
  let X := t^7000
  let R := t^6600
  have tp : 0<t := by omega
  have qp : 0<Q := pow_pos tp _
  have zp : 0<T := pow_pos tp _
  have xp : 0<X := pow_pos tp _
  have xq : Q≤X^2 := by
    dsimp only [Q,X];rw [←pow_mul];exact Nat.pow_le_pow_right tp (by omega)
  have powge : 2*t^(k+1)≤R*T := by
    dsimp only [R,T];rw [←pow_add,show 6600+h=k+1+1 by dsimp [h];omega,pow_succ t (k+1)]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (t^(k+1)) two
  have rt (i) (hi : i∈L) : 2*(i.1/(T+1))≤R := by
    apply (Nat.le_of_mul_le_mul_right · (by omega : 0<T+1))
    calc 2*(i.1/(T+1))*(T+1)=2*((i.1/(T+1))*(T+1)) := by ring
         _≤2*i.1 := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
         _≤2*t^(k+1) := Nat.mul_le_mul_left _ (upper i hi)
         _≤R*(T+1) := powge.trans (Nat.mul_le_mul_left _ (by omega))
  have small : coeffSize a b c d*T^3<Q^2 := by
    calc _≤t*T^3 := Nat.mul_le_mul_right _ coef
         _=t^(h*3+1) := by rw [pow_succ t (h*3),pow_mul];exact Nat.mul_comm ..
         _<t^(k*2) := Nat.pow_lt_pow_right (by omega) (by dsimp [h];omega)
         _=Q^2 := pow_mul ..
  have count := primitive_bad ha irr L qp xp roots lower rt small
  have cnt : (∑i∈badLines L R,population X i)≤(2*T+1)^2*(8*X^2/Q+1) := count
  have aT : (2*T+1)^2≤9*T^2 := by nlinarith
  have budget : T^2*t^2≤Q := by
    dsimp only [T,Q];rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right tp (by dsimp [h];omega)
  have price : (8*X^2/Q+1)*Q≤9*X^2 := by
    have z := Nat.div_mul_le_self (8*X^2) Q
    nlinarith only [z,xq]
  calc _≤((2*T+1)^2*(8*X^2/Q+1))*t^2 := Nat.mul_le_mul_right _ cnt
       _≤(9*T^2)*(8*X^2/Q+1)*t^2 := by gcongr
       _=9*((8*X^2/Q+1)*(T^2*t^2)) := by ring
       _≤9*((8*X^2/Q+1)*Q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ budget)
       _≤81*X^2 := by linarith only [price]

set_option maxRecDepth 40000 in
theorem all_bad {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    (t : ℕ) (two : 2≤t) (coef : coeffSize a b c d ≤ t)
    (L : Finset (ℕ×ℕ)) (roots : ∀ i∈L,RootLine a b c d i)
    (upper : ∀ i∈L,i.1<t^13001) :
    (∑ i∈badLines L (t^6600),population (t^7000) i)*t^2≤
      13001*81*(t^7000)^2 := by
  let X := t^7000
  let B := badLines L (t^6600)
  let part (k : ℕ) := L.filter fun i => Nat.log t i.1=k
  let bad (k : ℕ) := badLines (part k) (t^6600)
  have cover : B⊆(range 13001).biUnion bad := by
    intro i hi
    change i∈badLines L (t^6600) at hi
    have bel := ((mem_badLines (i:=i) (lines:=L) (R:=t^6600)).mp hi).1
    have non := ((mem_badLines (i:=i) (lines:=L) (R:=t^6600)).mp hi).2
    have lim := Nat.log_lt_of_lt_pow (roots i bel).prime.ne_zero (upper i bel)
    refine (mem_biUnion (s:=range 13001) (t:=bad)).mpr ⟨Nat.log t i.1,mem_range.mpr lim,?_⟩
    exact (mem_badLines (i:=i) (lines:=part (Nat.log t i.1)) (R:=t^6600)).mpr ⟨mem_filter.mpr ⟨bel,rfl⟩,non⟩
  have cost (k : ℕ) (hk : k∈range 13001) :
      (∑i∈bad k,population X i)*t^2≤81*X^2 := by
    have label (i) (hi : i∈part k) : i∈L ∧ Nat.log t i.1=k := mem_filter.mp hi
    have lower (i) (hi : i∈part k) : t^k≤ i.1 := by
      rw [←(label i hi).2]; exact Nat.pow_log_le_self _ (roots i (label i hi).1).prime.ne_zero
    have high (i) (hi : i∈part k) : i.1<t^(k+1) := by
      rw [←(label i hi).2]; exact Nat.lt_pow_succ_log_self (by omega) _
    by_cases big : 6600≤k
    · exact band ha irr t k two coef big (by have := mem_range.mp hk;omega)
        (part k) (fun i hi => roots i (label i hi).1) lower (fun i hi => (high i hi).le)
    · have nil : bad k=∅ := eq_empty_iff_forall_notMem.mpr (by
        intro i hi; obtain ⟨bel,non⟩ := mem_badLines.mp hi
        exact non (short_cover i (roots i (label i bel).1).prime
          ((high i bel).le.trans (Nat.pow_le_pow_right (by omega) (by omega)))))
      simp [nil]
  have sep : Set.PairwiseDisjoint (↑(range 13001)) bad := by
    intro m hm n hn ne
    apply disjoint_left.mpr
    intro i hmi hni
    have sm : Nat.log t i.1=m := (mem_filter.mp (mem_badLines.mp hmi).1).2
    have sn : Nat.log t i.1=n := (mem_filter.mp (mem_badLines.mp hni).1).2
    exact ne (sm.symm.trans sn)
  have join : (∑i∈B,population X i)≤∑k∈range 13001,∑i∈bad k,population X i :=
    (sum_le_sum_of_subset cover).trans_eq (sum_biUnion sep)
  calc _≤(∑k∈range 13001,∑i∈bad k,population X i)*t^2 := Nat.mul_le_mul_right _ join
       _=∑k∈range 13001,(∑i∈bad k,population X i)*t^2 := sum_mul ..
       _≤∑_k∈range 13001,81*X^2 := sum_le_sum cost
       _=_ := by simp; ring

#print axioms all_bad
#print axioms band
end ThreeCubesResearch.CubicHarmonicBadLines
