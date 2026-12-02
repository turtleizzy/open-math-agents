import CubicGapEvaluationBasis
import CubicGapSimultaneousSix
import CubicGapSeeds

/-! A hypothetical counterexample has arbitrarily large fixed-gap pairs of
exact denominators whose six crossed secants simultaneously clear every old
prime, including arbitrary powers. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapCounterexampleChords
open Polynomial CubicPath CubicGapCrossedGeometry CubicGapCrossedReturn
open PrimeDenominatorForms CubicGapOrbit CubicGapSeeds CubicGapInitial
open SumOfThreeCubes

private theorem primitive_at {R D a : ℤ} (c : IsCoprime R D)
    (bound : ∀ k : ℤ, k∣D → k∣a → k∣R) : IsCoprime D a := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro p hp dp ap
  have pi := Int.natCast_dvd.mpr dp
  have dv := bound p pi (Int.natCast_dvd.mpr ap)
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (c.isUnit_of_dvd' dv pi)

/-- On a hypothetical counterexample, the input denominators are exact in
each of the three affine coordinates, and every chord is a finite point.
The statement does not bound the size of its new denominator. -/
theorem every_counterexample {n : ℤ} (admissible : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (unrep : ¬IsSumOfThreeCubes n) (M : ℤ) (mn : M≠0) :
    ∃ K : ℤ, 0<K ∧ ∀ H : ℤ, ∃ P Q : Point ℤ, On n P ∧ On n Q ∧
      H < |P 3| ∧ H < |Q 3| ∧ abs (|P 3|-|Q 3|)=K ∧ IsCoprime (P 3) (Q 3) ∧
      IsCoprime M (P 3*Q 3) ∧ (∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc) ∧
        IsCoprime (Q 3) (Q i.castSucc)) ∧
      ∀ σ : Perm, let Z := chord n P (permute σ Q)
        On n Z ∧ Z 3≠0 ∧ IsCoprime (P 3*Q 3) (Z 3) := by
  obtain ⟨A,B,C,D,R,rn,ha,hc,irr,on,bd⟩ := CubicCancellation.bounded_family admissible unrep
  let F : Coefficients := ![A,B,C,D]
  have chartZ (x y : ℤ) : chart F x y=TangentPencil.atBinary A B C D x y := by
    funext i; simp [chart,F,TangentPencil.atBinary]
  have chartQ : chart F (X:ℚ[X]) 1=CubicCancellation.coordinates A B C D := by
    funext i; simp [chart,F,TangentPencil.atBinary,CubicCancellation.coordinates,polynomial]
  have coord := CubicCancellation.coordinate_coprime unrep A B C D ha hc irr on
  have cop (i : Fin 3) : IsCoprime (chart F (X:ℚ[X]) 1 3) (chart F (X:ℚ[X]) 1 i.castSucc) := by
    rw [chartQ]; exact coord.2 i
  have surf : On (Polynomial.C (n:ℚ)) (chart F (X:ℚ[X]) 1) := chartQ ▸ coord.1
  have ir : Irreducible (chart F (X:ℚ[X]) 1 3) := by rw [chartQ]; exact irr
  have deg : (chart F (X:ℚ[X]) 1 3).natDegree=3 := by
    rw [chartQ]
    have non : (A 3:ℚ)≠0 := by exact_mod_cast ha
    dsimp [CubicCancellation.coordinates,polynomial]; compute_degree!
  have nf := of_irreducible ha irr
  have hd := GoodPrimeProgressions.discriminant_ne_zero (f:=![A 3,B 3,C 3,D 3]) ha irr
  obtain ⟨orig⟩ := initial hc nf (by decide : 0<(30:ℕ))
  obtain ⟨p⟩ := prepare nf hd (by decide) orig
  have dir : p.s≠0 ∨ p.t≠0 := by
    by_contra! eqn
    have bad := p.positive
    simp [CubicGapDirections.hessian,CubicGapDirections.quadratic,eqn.1,eqn.2] at bad
  obtain ⟨cert⟩ := CubicGapEvaluationBasis.witnesses F p.s p.t dir n ir deg cop surf
  have small (q : ℕ) (hq : q.Prime) (hle : q≤6) : ¬(q:ℤ)∣inputs F p.s p.t p.u p.v := by
    have dst : (q:ℤ)∣30 := by interval_cases q <;> norm_num at *
    have both : IsCoprime (30:ℤ) (inputs F p.s p.t p.u p.v) := p.plus_unit.mul_right p.minus_unit
    exact fun h => (Nat.prime_iff_prime_int.mp hq).not_isUnit (both.isUnit_of_dvd' dst h)
  obtain ⟨K,kp,grow⟩ := CubicGapSimultaneousSix.all_six_avoiding (n:=n) cert dir nf ⟨0,cop 0⟩
    p.positive p.nonsquare p.pair.2.2 small (R*M) (mul_ne_zero rn mn)
  refine ⟨K,kp,fun H => ?_⟩
  obtain ⟨x,y,prim,hx,hy,gap,keep,clean⟩ := grow (max H 1)
  let P := chart F (x+p.s) (y+p.t)
  let Q := chart F (x-p.s) (y-p.t)
  have cp : IsCoprime (R*M) (P 3*Q 3) := keep
  have honP : On n P := by dsimp [P]; rw [chartZ]; exact on ..
  have honQ : On n Q := by dsimp [Q]; rw [chartZ]; exact on ..
  have red (a b : ℤ) (pr : IsCoprime a b) (h : IsCoprime R (chart F a b 3)) (i : Fin 3) :
      IsCoprime (chart F a b 3) (chart F a b i.castSucc) := by
    apply primitive_at h
    rw [chartZ]; intro k kh; exact bd a b k pr kh i
  refine ⟨P,Q,honP,honQ,(le_max_left ..).trans_lt hx,(le_max_left ..).trans_lt hy,
    gap,prim.2.2,cp.of_mul_left_right,fun i => ⟨red _ _ prim.1 cp.of_mul_left_left.of_mul_right_left i,
    red _ _ prim.2.1 cp.of_mul_left_left.of_mul_right_right i⟩,?_⟩
  intro σ
  have c : IsCoprime (P 3*Q 3) (chord n P (permute σ Q) 3) := clean σ
  refine ⟨chord_on honP (permute_on honQ),?_,c⟩
  intro z
  rw [z,isCoprime_zero_right] at c
  have un := isUnit_of_mul_isUnit_left c
  have vs : |P 3|=1 := by rcases Int.isUnit_iff.mp un with l|l <;> simp [l]
  change max H 1 < |P 3| at hx
  omega

#print axioms every_counterexample
end ThreeCubesResearch.CubicGapCounterexampleChords
