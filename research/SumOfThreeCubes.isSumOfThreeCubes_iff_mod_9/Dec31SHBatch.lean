import Dec31SHCount

/-! A finite upper bound on the number of primes supporting the same quadratic residues and sufficiently small lifts. -/
namespace ThreeCubesResearch.Shared

set_option maxHeartbeats 800000
noncomputable section

variable {p w s k j : ℕ} {a b c d x y z n u v m : ℤ}


open Stride FX.Mesh DyadicCount Finset
open scoped Classical

variable {T : ℕ → Vec} {A B X Y Z V W : Vec} {D R S C K H δ t : ℤ}
  {q m₀ h u₀ r L : ℕ} {I : Finset ℕ}


structure Batch (T : ℕ → Vec) (I : Finset ℕ) (L : ℕ) (A B V : Vec) (δ H D a b : ℤ) :
    Prop where
  primes : ∀ p ∈ I, Nat.Prime p
  select : V=A ∨ V=B
  bound : ∀ p ∈ I, |dot V (T p)| ≤ H
  cost : ∀ p ∈ I, Small T p L A B δ
  dataPoint : ∀ p ∈ I, ∃ t : ℤ, (p:ℤ) ∣ t^2-δ ∧ Seven.parallel p (A+t • B) (T p) ∧
    (p:ℤ) ∣ D*dot V (T p)-a-t*b

theorem Batch.size (s : Batch T I L A B V δ H D a b) (row : Row n T)
    (ne : I.Nonempty) (nq : Anisotropic δ) (u : b ≠ 0)
    (f : ((L:ℤ)+1)*(2*H)<2^L) :
    (∏ p ∈ I, (p:ℤ)) ≤ (|D| *H+|a|)^2+|δ| *b^2 := by
  obtain ⟨q,hq⟩ := ne
  apply quadratic_size nq u s.primes (s.bound q hq)
  intro p e
  have obs (l : ℕ) (g : l ∈ I) : LG.Reads T l V L := by
    obtain ⟨t,m,h,_⟩ := s.dataPoint l g
    exact (s.cost l g).read row nq h m s.select
  rw [projections (obs q hq) (obs p e) (s.bound q hq) (s.bound p e) f]
  obtain ⟨t,m,_,v⟩ := s.dataPoint p e
  exact ⟨t,v,m⟩

theorem Batch.limit (s : Batch T I L A B V δ H D a b) (row : Row n T)
    (ne : I.Nonempty) (nq : Anisotropic δ) (u : b ≠ 0)
    (f : ((L:ℤ)+1)*(2*H)<2^L) (lo : ∀ p ∈ I, R ≤ (p:ℤ)) (r : 1 ≤ R)
    (g : (|D| *H+|a|)^2+|δ| *b^2 < R^4) : I.card ≤ 3 := by
  by_contra! z
  apply g.not_ge
  have h := s.size row ne nq u f
  apply le_trans _ h
  apply le_trans (pow_le_pow_right₀ r (by omega : 4 ≤ I.card))
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => by omega) lo

#print axioms Batch.size
#print axioms Batch.limit

end
end ThreeCubesResearch.Shared
