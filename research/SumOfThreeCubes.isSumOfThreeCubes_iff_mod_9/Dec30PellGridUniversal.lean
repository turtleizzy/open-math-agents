import Dec30PellGridInfinite

/-! For every admissible level one infinite set of primes permits arbitrary finite cube-class prescriptions. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed
variable {s : Seed n P} {S T : Finset ℕ} {p : ℕ}

theorem Rich.point (i : s.Rich S) {t : ℕ → ℤ} (a : ∀ p ∈ S, (t p:ZMod p)≠0) :
    ∃ x y z d, Mixed n x y z d ∧ P x y z d ∧ Checks S t x y z d := by
  obtain ⟨k,w⟩ := i.2 t a
  obtain ⟨x,y,z,d,b,g,r,l⟩ := s.decode k
  refine ⟨x,y,z,d,b,g,fun p hp => w p hp _ _ _ _ b.row.level ?_ ?_⟩
  · rw [r]
  rw [l]

theorem Rich.grid (i : s.Rich S) (op : Stable P)
    (t : ℕ → ℤ) (a : ∀ p ∈ S, (t p:ZMod p)≠0) (bad : Finset ℚ) :
    Grid n (fun a b c d => P a b c d ∧ Checks S t a b c d ∧
      More S t a b c d ∧ Free bad a c) := by
  obtain ⟨x,y,z,d,w,m,l⟩ := i.point a
  have st := meet op (Checks.stable S t (fun p hp => (i.1 p hp).1.prime))
  have g := grid_free_of w s.nz st ⟨m,l⟩ bad
  intro I
  obtain ⟨j,hj,nj,f⟩ := g I
  refine ⟨j,hj,nj,?_⟩
  intro J
  obtain ⟨k,hk,nk,A,B,C,D,r,⟨⟨q,e⟩,c⟩,b,v,u⟩ := f J
  refine ⟨k,hk,nk,A,B,C,D,r,⟨q,e,?_,c⟩,b,v,u⟩
  intro p hp
  obtain ⟨a1,b1,c1⟩ := e p hp
  have pr := (i.1 p hp).1.prime
  have cp := (i.1 p hp).1.three
  exact ⟨a1.lift pr cp,b1.lift pr cp,c1.lift pr cp⟩
end Seed

def Flexible (n : ℤ) (P : Test) :=
  ∃ T : Set ℕ, T.Infinite ∧ (∀ p ∈ T, Nat.Prime p ∧ p%3=1) ∧
   ∀ S : Finset ℕ, (↑S : Set ℕ) ⊆ T →
    ∀ t : ℕ → ℤ, (∀ p ∈ S, (t p:ZMod p)≠0) →
      ∀ bad : Finset ℚ, Grid n (fun a b c d => P a b c d ∧ Checks S t a b c d ∧
        More S t a b c d ∧ Free bad a c)

theorem Seed.flexible (s : Seed n P) (op : Stable P) : Flexible n P := by
  obtain ⟨T,h,g⟩ := s.infinite
  refine ⟨T,h,?_,fun S u => (g S u).grid op⟩
  intro p hp
  have i := g {p} (by simpa)
  obtain ⟨q,r,_⟩ := i.1 p (Finset.mem_singleton_self p)
  exact ⟨q.prime,by have := q.prime.two_le;omega⟩

theorem universal (nz : n≠0) (ad : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    ∃ s : ℤ, n ∣ s-1 ∧ IsCoprime s (3*n) ∧ (¬Twelve n → s=1) ∧
      Flexible n (Scaled (3*n) s) := by
  obtain ⟨s,i,j,k,w,_⟩ := level nz ad
  exact ⟨s,i,j,k,w.flexible (scaled_stable (n:=3*n) (dvd_mul_right _ _) (by omega) s)⟩

#print axioms Seed.flexible
#print axioms universal

end ThreeCubesResearch.PellGrid
