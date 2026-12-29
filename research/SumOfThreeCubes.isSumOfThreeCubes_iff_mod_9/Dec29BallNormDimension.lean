import Dec29BallNormDivide

/-! Intersection multiplicities over the cubic field from the degree of a norm. -/
namespace ThreeCubesResearch.BallNorm

open Polynomial Module MapThree
noncomputable section

variable {K S : Type*} [Field K] [CommRing S] [IsDomain S]
    [Algebra K[X] S] [Algebra K S] [IsScalarTower K K[X] S]

theorem intersection (e : Basis (Fin 3) K[X] S)
    {q : K[X]} {z : S}
    (h0 : e 0=1) (h1 : e 1=z) (h2 : e 2=z^2)
    (hz : z^3=algebraMap K[X] S q)
    {b : K} [Fact (Irreducible (X^3-C b))]
    {f g h : S} (he : f^3+g^3+h^3=algebraMap K S b)
    {P Q R : K[X]} {A B C L : K} {d : ℕ}
    (hf : f+g=P • e 0+Q • e 1+R • e 2)
    (hp : Top P (d+2) A) (hq : Top Q (d+1) B)
    (hr : Top R d C) (hc : Top q 3 L)
    (hw : A^3+L*B^3+L^2*C^3-3*L*A*B*C≠0) :
    letI := extend b _ (extract he)
    Module.finrank (RootRing b) (S ⧸ Ideal.span ({f+g} : Set S))=d+2 := by
  have hdeg : (Algebra.norm K[X] (f+g)).natDegree=3*(d+2) := by
    rw [hf,cubic_norm e h0 h1 h2 hz]
    exact top_cubic hp hq hr hc hw
  have hn : f+g≠0 := by
    have : Module.Free K[X] S := Module.Free.of_basis e
    have : Module.Finite K[X] S := Module.Finite.of_basis e
    intro ha
    rw [ha,Algebra.norm_zero,natDegree_zero] at hdeg
    omega
  apply divide _ (extract he)
  rw [finrank_quotient_span_eq_natDegree_norm e hn]
  exact hdeg

#print axioms intersection
end

end ThreeCubesResearch.BallNorm
