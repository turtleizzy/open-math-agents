import Dec30LBDouble

/-! A maximal alignment and an independent pair give two short vectors. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

structure Watch (P : ℕ → Vec) (M s r N D q : ℕ) (W : Vec) : Prop where
  pos : 0 < q
  good : q.Coprime M
  ne : W ≠ 0
  here : along P q W
  more : along P (q*s^N) W
  edge : Edge P q N W
  small : (factor D s r:ℤ)*sz W^3 < (r:ℤ)*q^2
  least : ∀ V, along P q V → V ≠ 0 → cross V W = 0 → sz W ≤ sz V
  paid : (q:ℤ)^2 ≤ (factor D s r:ℤ)*sz W^3

structure Input (N M D s C : ℕ) : Prop where
  sp : 1 < s
  sm : s.Coprime M
  pos : 0 < N
  sfree : N.Coprime s
  mfree : N.Coprime M
  clean : ∀ v : ℕ, 0 < v → v ≤ 6*C → N.Coprime v
  fee : 0 < factor D s C
  test : Test N (factor D s C)

theorem combine (f : Profile M P) (init : Watch P M s r N D q W)
    (input : Input N M D s C) (i : along P q U) (j : along P q V)
    (l : sz U^3 ≤ (C:ℤ)*q^2) (k : sz V^3 ≤ (C:ℤ)*q^2)
    (g : Coordinates W U V (P (q*N)) q c a x y)
    (ne : det W U V ≠ 0) (unit : N.Coprime c.natAbs) :
    ∃ Q : ℕ, q ∣ Q ∧ 0 < Q ∧ Q.Coprime M ∧ Two P D Q := by
  have h := init.pos
  have co := init.good
  have e := g.unit f h co input.pos input.mfree init.here i j init.edge unit
  obtain ⟨b,bn,bp,t,u,v,s₁,s₂,pair,mu,mv⟩ := input.test _ _ e
  obtain ⟨d,dp,dv,d₂,dd⟩ := balance input.sp bn bp input.pos
  have w := along.descend f init.more (Nat.mul_dvd_mul_left q dv)
    (Nat.mul_pos h (pow_pos (Nat.zero_lt_of_lt input.sp) _))
  have bd : b.Coprime d :=
    ((input.sfree.of_dvd_left bn).pow_right N).of_dvd_right dv
  have dm : d.Coprime M := (input.sm.pow_left N).of_dvd_left dv
  refine ⟨q*b*d,dvd_trans (dvd_mul_right ..) (dvd_mul_right ..),by positivity,
    (co.mul_left (input.mfree.of_dvd_left bn)).mul_left dm,_,_,scaled_ok f w b (Nat.mul_pos h dp) bp,
    lift_ok f h input.pos dp w i j bd bn g s₁ s₂,?_,?_,cross_ne ne bp dp pair⟩
  · exact shrink (budget_w init.small bp dd (abs_of_nonneg (Int.natCast_nonneg b)).le)
  exact lift_len h bp input.fee d₂ dd init.small l k mu mv t a

#print axioms combine

end
end ThreeCubesResearch.LB
