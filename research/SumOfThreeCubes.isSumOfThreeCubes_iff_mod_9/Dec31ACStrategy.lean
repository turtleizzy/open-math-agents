import Dec31ACLater

/-! A finite challenge at a divisor and one prime suffices for the unrestricted signed representation conclusion. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

open Finset
open scoped Classical

variable {I : Finset ℕ} {L : ℕ}
  {T F : ℕ → Vec} {a₀ : ℕ → ℤ}

/-- Only the first batch must be shared. All possible replies to a challenge are existential. -/
def Strategy (R n : ℤ) (I : Finset ℕ) (X : Vec) :=
  First R n I X ∧
    ∀ s : ℕ, s ∣ baseProduct I → R^50303 < (s:ℤ) →
      ∀ p : ℕ, p.Prime → (p:ℤ) ≤ R^300 →
        ∃ k Z Y, Later R n s X (p^k) Z Y

theorem Strategy.solve (g : Strategy R n I X) : Represented n := by
  by_contra hn
  obtain ⟨s,P,d,l,h,f,pr⟩ := g.1.system (nz_of_absent hn)
  apply hn
  apply AC.solve h l f pr
  intro p hp pl
  obtain ⟨k,Z,Y,t⟩ := g.2 s d l p hp pl
  obtain ⟨W,a,u⟩ := t.test (g.1.free.squarefree_of_dvd d) h.big h.level (nz_of_absent hn)
  exact ⟨k,Y,W,a,u⟩

#print axioms Strategy.solve

end
end ThreeCubesResearch.AC
