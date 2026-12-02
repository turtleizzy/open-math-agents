import CubicHarmonicLatticeWeight
import CubicHarmonicUpperWeight

/-! The number of rough points in a short square intersected with a translated
root lattice lies between constant multiples of its local-density prediction,
up to an explicit error uniform in the prime and slope. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicLatticeSieve
open Finset SquarefreeBonferroni SquarefreeCubicSlopeLattices SquarefreeCubicDensities
  CubicHarmonicLatticeWeight
open scoped Classical

def sift (a b c d : ℤ) (G : Finset (ℤ×ℤ)) (S : Finset ℕ) : Finset (ℤ×ℤ) :=
  G.filter (fun z => ∀l∈S, hit a b c d z l=false)

theorem two_sided (a b c d : ℤ) {p R : ℕ} [Fact p.Prime] (r s : ZMod p)
    (rep : ∀ v : ZMod p, ∃ z : ℤ×ℤ, residue r z=v ∧ |z.1|≤(R:ℤ) ∧ |z.2|≤(R:ℤ))
    (x y : ℤ) (X Q N : ℕ) (small : Finset ℕ) (P : BlockIndex→Finset ℕ)
    (dj : ∀i∈blockSet N,∀j∈blockSet N,i≠j → Disjoint (P i) (P j))
    (ds : Disjoint small ((blockSet N).biUnion P))
    (prime : ∀l∈small∪(blockSet N).biUnion P,l.Prime) (out : p∉small∪(blockSet N).biUnion P)
    (early : ∀l∈small,density a b c d l≤1)
    (localSmall : ∀j∈blockSet N,∀l∈P j,0≤density a b c d l ∧ density a b c d l≤1/211)
    (mass : ∀j∈blockSet N,(∑l∈P j,density a b c d l)≤21/10)
    (level : ∀ t∈(small∪(blockSet N).biUnion P).powerset,
      withSmall small ((blockSet N).biUnion P) (blockWeight (blockSet N) P cutoffHalf) t≠0 → (∏l∈t,l)≤Q)
    (room : 2*(Q*(R+1))≤X) :
    let S := small∪(blockSet N).biUnion P
    let C := (sift a b c d (fiber r s x y X) S).card
    let M := (X:ℝ)^2*(∏l∈S,(1-density a b c d l))
    let E := 6*(X:ℝ)*Q^2*(R+1)
    (1/20:ℝ)*M ≤ (p:ℝ)*C+E ∧ (p:ℝ)*C ≤ 20*M+E := by
  let J := blockSet N
  let B := J.biUnion P
  let S := small∪B
  let G := fiber r s x y X
  let g := density a b c d
  let f (z : ℤ×ℤ) (l : ℕ) := if hit a b c d z l then (1:ℝ) else 0
  let low := withSmall small B (blockWeight J P cutoffHalf)
  let high := withSmall small B (CubicHarmonicUpperWeight.upperWeight J P cutoffHalf)
  let V := ∏l∈S,(1-g l)
  let E := 6*(X:ℝ)*Q^2*(R+1)
  let C := (sift a b c d G S).card
  have cardC : (∑z∈G,if ∀l∈S,hit a b c d z l=false then (1:ℝ) else 0)=(C:ℝ) := by
    simp [C,sift]
  have pl : (∑z∈G,evaluate S low (f z))≤(C:ℝ) := by
    rw [←cardC];exact sum_le_sum (fun z _ => extended_pointwise J P dj small ds cutoffHalf (hit a b c d z))
  have ph : (C:ℝ)≤∑z∈G,evaluate S high (f z) := by
    rw [←cardC];exact sum_le_sum (fun z _ => CubicHarmonicUpperWeight.pointwise J P dj small ds cutoffHalf (hit a b c d z))
  have wl := weighted a b c d r s rep x y X Q S prime out low
    (fun t _ => extended_abs J P small cutoffHalf t) level room
  have wh := weighted a b c d r s rep x y X Q S prime out high
    (fun t _ => CubicHarmonicUpperWeight.unit J P small cutoffHalf t)
    (fun t ht nz => level t ht (CubicHarmonicUpperWeight.support J P small cutoffHalf t nz)) room
  change |(p:ℝ)*(∑z∈G,evaluate S low (f z))-(X:ℝ)^2*evaluate S low g|≤E at wl
  change |(p:ℝ)*(∑z∈G,evaluate S high (f z))-(X:ℝ)^2*evaluate S high g|≤E at wh
  have u0 : 0≤∏l∈small,(1-g l) := prod_nonneg (fun l hl => sub_nonneg.mpr (early l hl))
  have ml : (1/20:ℝ)*V≤evaluate S low g := by
    change _≤evaluate (small∪B) (withSmall small B _) g
    rw [eval_withSmall _ _ ds]
    dsimp only [V,S]
    rw [prod_union ds,←mul_assoc,mul_comm (1/20:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (grouped_weight N P dj g localSmall mass) u0
  have mh : evaluate S high g≤20*V := by
    change evaluate (small∪B) (withSmall small B _) g≤_
    rw [eval_withSmall _ _ ds]
    dsimp only [V,S]
    rw [prod_union ds,←mul_assoc,mul_comm (20:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (CubicHarmonicUpperWeight.model N P dj g localSmall mass) u0
  change _≤(p:ℝ)*C+E ∧ (p:ℝ)*C≤_
  constructor
  · linarith only [(abs_le.mp wl).1,mul_le_mul_of_nonneg_left pl (Nat.cast_nonneg (α:=ℝ) p),
      mul_le_mul_of_nonneg_left ml (sq_nonneg (X:ℝ))]
  · linarith only [(abs_le.mp wh).2,mul_le_mul_of_nonneg_left ph (Nat.cast_nonneg (α:=ℝ) p),
      mul_le_mul_of_nonneg_left mh (sq_nonneg (X:ℝ))]

#print axioms two_sided
end ThreeCubesResearch.CubicHarmonicLatticeSieve
