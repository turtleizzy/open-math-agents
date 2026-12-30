import Dec30QCFrmReal
import Dec30QCFrmEncode
import Dec30QCPivFixed

/-! A finite normalized menu for all deformations and large reflected rows using real twists. -/
namespace ThreeCubesResearch.QC

namespace Frm

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox Piv

variable {n k c r y z s : ℤ} {d q : Eis} {A B : Vec ℤ} {E G H : Vec Eis}


open SumOfThreeCubes

theorem finite (n : ℤ) : {p : ℤ × Eis | 1 ≤ p.1 ∧ p.1 ≤ 6*|n| ∧ Offer n p.1 p.2}.Finite := by
  have a := Set.finite_Icc 1 (6*|n|)
  have b := (a.prod a).image (fun p : ℤ × ℤ => (p.1,(p.2:Eis)))
  have t := (Piv.menu_finite n).image (fun p : ℤ × Eis => (p.1,twist p.1 p.2))
  apply (b.union t).subset
  rintro ⟨c,d⟩ ⟨h,k,l⟩
  change Offer n c d at l
  rcases l with ⟨a',m,v,rfl⟩|⟨q,m,v,rfl⟩
  · exact Or.inl ⟨(c,a'),⟨⟨h,k⟩,⟨m,v⟩⟩,rfl⟩
  · exact Or.inr ⟨(c,q),⟨⟨h,k⟩,m,v⟩,rfl⟩

def Find (n k : ℤ) : Prop :=
  ∃ c d r z A B E G, 1 ≤ c ∧ c ≤ 6*|n| ∧ Offer n c d ∧ r ≠ 0 ∧
    Frame n c d r z A B E G ∧ aim n k d r G=0

theorem find_iff (hn : ¬∃ i : ℤ, i^3=n) : Find n k ↔ Ready n k := by
  rw [ready_iff hn]
  constructor
  · rintro ⟨c,d,r,z,A,B,E,G,_,_,_,hr,h,g⟩
    obtain ⟨y,_,e⟩ := h.decode hr g
    exact ⟨r,y,z,hr,e⟩
  · rintro ⟨r,y,z,hr,e⟩
    obtain ⟨c,d,A,B,E,G,u,v,w,f,_,g⟩ := lift hn hr e
    exact ⟨c,d,r,z,A,B,E,G,u,v,w,hr,f,g⟩

theorem target (hn : ¬∃ i : ℤ, i^3=n) : IsSumOfThreeCubes n ↔ Find n 0 :=
  (Piv.pointwise hn).trans (find_iff hn).symm

theorem nodal_supply (hn : ¬∃ i : ℤ, i^3=n) (L : ℤ) :
    ∃ c a r y z : ℤ, ∃ A B P E, (1 ≤ c ∧ c ≤ 6*|n|) ∧ (1 ≤ a ∧ a ≤ 6*|n|) ∧
      Frame n c (a:Eis) r z A B E (conj (turn P)) ∧ r ≠ 0 ∧
      N n A=c*(y+z) ∧ N n P=a*(y+(z-r)) ∧
      aim n 1 (a:Eis) r (conj (turn P))=0 ∧
      L < |r| ∧ L*|r|^3 < z^2 := by
  obtain ⟨c,q,h⟩ := Piv.fixed hn
  obtain ⟨r,y,z,t,A,B,E,H,g,_,_,_,_,_,l,_,m⟩ := h L
  obtain ⟨u,_,v⟩ := g.decode
  obtain ⟨d,a,J,K,P,Z,p,i,f,t₀,t₁,b⟩ := real hn v
  exact ⟨d,a,r,u,z,J,K,P,Z,p,i,f,g.ne,t₀,t₁,b,l,m⟩

#print axioms finite
#print axioms find_iff
#print axioms target
#print axioms nodal_supply

end Frm

end ThreeCubesResearch.QC
