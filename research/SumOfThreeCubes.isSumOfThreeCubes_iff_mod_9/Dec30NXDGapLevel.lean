import Dec30NXDGapProgression
import Dec30NXDGapEliminate

/-! The constructed level, with an unconditional obstruction to all sufficiently smooth local pair sums. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace DGap

variable {p n h : ℤ} {H : ℕ}

def Level (H : ℕ) (n : ℤ) : Prop :=
  n%9=6 ∧ n%8=2 ∧
  (¬∃ x y z : ℚ, (n:ℚ)=z^3+x^3+y^3 ∧ x+y=1) ∧
  ∀ q : ℕ, q.Prime → 3<q → q≤H → Stops n q

theorem Suitable.obstruction (s : Suitable H p) (f : 4*n=1-p^2)
    (q : ℕ) (hq : q.Prime) (i : 3<q) (j : q≤H) : Stops n q := by
  obtain ⟨c,a,e⟩ := s.2.2 q hq i j
  obtain ⟨t,k⟩ := e.dvd
  have w := gap_class f (show p=1-2*(q:ℤ)^2*c+(q:ℤ)^3*t by omega)
  have x : ¬(q:ℤ)∣2 := fun u => by
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (by exact_mod_cast u)
    omega
  have d : IsCoprime ((q:ℤ)^3) 4 := by
    rw [show (4:ℤ)=2^2 by rfl]
    exact ((Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr x).pow
  obtain ⟨r,l⟩ := d.dvd_of_dvd_mul_left w
  exact ⟨c,r,by omega,a⟩

theorem levels (H B : ℕ) : ∃ n : ℤ, n < -(B:ℤ) ∧ Level H n := by
  obtain ⟨p,hp,w,s⟩ := prime H (4*B+3)
  obtain ⟨k,i⟩ : 32∣(p:ℤ)-5 := by have := s.2.1;omega
  obtain ⟨r,j⟩ : 9∣(p:ℤ)-2 := by have := s.1;omega
  let n := -6-80*k-256*k^2
  have f : 4*n=1-(p:ℤ)^2 := by
    rw [show (p:ℤ)=32*k+5 by omega]
    dsimp [n]
    ring
  have a : (p:ℤ)^2=4+9*(4*r+9*r^2) := by
    rw [show (p:ℤ)=9*r+2 by omega]
    ring
  refine ⟨n,?_,by omega,by dsimp [n];omega,
    no_pair hp (by omega) (by have := s.1;omega) f,s.obstruction f⟩
  nlinarith [show 4*(B:ℤ)+3<(p:ℤ) by omega]

theorem Level.unique (l : Level H n) (s : Local n h)
    (a : ∀ q : ℕ, q.Prime → (q:ℤ)∣h → q≤H) : h=1 :=
  s.unique l.1 l.2.1 (fun q hp v d => l.2.2.2 q hp v (a q hp d))

theorem Level.large (l : Level H n) {x y z : ℤ} (e : z^3+x^3+y^3=n) :
    ∃ q : ℕ, q.Prime ∧ H<q ∧ (q:ℤ)∣x+y := by
  by_contra! b
  have g := l.unique (of_triple e) (by
    intro q hp d
    by_contra! i
    exact b q hp i d)
  exact l.2.2.1 ⟨x,y,z,by exact_mod_cast e.symm,by exact_mod_cast g⟩

#print axioms levels
#print axioms Level.unique
#print axioms Level.large

end DGap

end ThreeCubesResearch.NX
