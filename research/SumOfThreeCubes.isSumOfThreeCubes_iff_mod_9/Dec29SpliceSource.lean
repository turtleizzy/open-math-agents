import Dec29SpliceGeometry
import UniformPrimeDenominatorTheorem

/-! A tangent chord with two coprime denominators through a center avoiding small primes. -/
namespace ThreeCubesResearch.Splice

open Stride UniformPrimeProgressions

theorem extend {n D : ℤ} (A : Vec) (c : cube A = n*D^3)
    (h : IsCoprime D 3) (u : ∀ i, IsCoprime D (A i)) :
    ∃ (E : ℤ) (B : Vec), Chord n D E A B := by
  let V : Vec := ![A 1^2+n*D^2,-A 0^2,0]
  let L : ℤ := A 0^2
  have tang : polar V A=n*L*D^2 := by
    simp only [polar,L,show V 0=A 1^2+n*D^2 from rfl,show V 1= -A 0^2 from rfl,show V 2=0 from rfl]
    ring
  have k : IsCoprime D (polar A V-n*D*L^2) := by
    have b : IsCoprime D (-(A 0*A 1*A 2^3)) :=
      (((u 0).mul_right (u 1)).mul_right (u 2).pow_right).neg_right
    have e : polar A V-n*D*L^2 =
        -(A 0*A 1*A 2^3)+D*(A 0*A 1*n*D^2+2*A 0*A 1^2*n*D+A 0*n^2*D^3-n*A 0^4) := by
      simp only [polar,L,show V 0=A 1^2+n*D^2 from rfl,show V 1= -A 0^2 from rfl,show V 2=0 from rfl]
      unfold cube at c
      linear_combination A 0*A 1*c
    rw [e]
    exact b.add_mul_left_right _
  have i : IsCoprime D (-3*(polar A V-n*D*L^2)*L) :=
    (h.neg_right.mul_right k).mul_right (u 0).pow_right
  exact ⟨_,_,intersect c tang (f:=cube V-n*L^3) rfl rfl i⟩

theorem source {n : ℤ} (nz : n≠0) (ok : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (L : ℕ) :
    ∃ (D E : ℤ) (A B : Vec), 1< D.natAbs ∧ Nat.Coprime D.natAbs L.factorial ∧
      Nat.Coprime D.natAbs 2 ∧ Chord n D E A B := by
  obtain ⟨D,A,d,t,c,u⟩ := finite_avoidance nz ok (L.factorial*(2*3)) (by positivity)
  push_cast at t
  have q : IsCoprime ((2:ℤ)*3) D := t.of_mul_left_right
  obtain ⟨E,B,ch⟩ := extend (n:=n) A c q.of_mul_left_right.symm u
  refine ⟨D,E,A,B,d,?_,?_,ch⟩
  · simpa using Int.isCoprime_iff_nat_coprime.mp t.of_mul_left_left.symm
  · simpa using Int.isCoprime_iff_nat_coprime.mp q.of_mul_left_left.symm

#print axioms extend
#print axioms source

end ThreeCubesResearch.Splice
