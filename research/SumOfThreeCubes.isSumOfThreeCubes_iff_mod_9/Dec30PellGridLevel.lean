import Dec30PellGridGrid

/-! Uniform choice of one Pell unit per level before specifying any extra primes or cube classes. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

def Extra (n s : ℤ) (w : Seed n (Scaled (3*n) s)) :=
  ∀ (S : Finset ℕ) (m : ℕ → ℕ) (t : ℕ → ℤ),
    (∀ p ∈ S, w.Good p) → (∀ p ∈ S, w.Period p (m p)) →
    (∀ p ∈ S, ∃ j, w.Hit p (t p) (Seed.other S m p*j)) →
    ∀ bad : Finset ℚ, Grid n (fun a b c d => Scaled (3*n) s a b c d ∧
      Checks S t a b c d ∧ More S t a b c d ∧ Free bad a c)

theorem level (nz : n≠0) (ad : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    ∃ s : ℤ, n ∣ s-1 ∧ IsCoprime s (3*n) ∧ (¬Twelve n → s=1) ∧
      ∃ w : Seed n (Scaled (3*n) s), Extra n s w := by
  obtain ⟨s,i,j,k,g⟩ := (sharper_local_iff nz).mpr ad
  obtain ⟨_,_,_,l⟩ := g.1 ∅
  obtain ⟨_,_,_,a,b,c,d,y,h,_⟩ := l ∅
  have st := scaled_stable (n:=3*n) (dvd_mul_right _ _) (by omega) s
  obtain ⟨w⟩ := prepare nz st y h
  refine ⟨s,i,j,k,w,?_⟩
  intro S m t good per hits bad
  exact w.grid st good per (w.supply_of_product S m t hits) bad

theorem solves {a b c d : ℤ} (w : Mixed n a b c d) (h : Trivial a c) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  have r : Row n a c b d := ⟨by linear_combination w.row.level,by linear_combination w.row.cube⟩
  obtain ⟨i,j,k,e⟩ := w.pr
  exact r.solve w.dn ⟨i,k,j,by linear_combination e⟩ h

#print axioms level
#print axioms solves

end ThreeCubesResearch.PellGrid
