import Dec30PellGridSeed

/-! Conic coordinates at every nonnegative power of the same unit. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed
variable (s : Seed n P)

def walk : ℕ → ℤ × ℤ
  | 0 => (X n s.u s.v s.c, Y s.v s.a s.b)
  | k+1 => let z := walk k
           (s.U*z.1 + discr s.u s.v*s.V*z.2, s.V*z.1 + s.U*z.2)

def modulus : ℤ := 2*ell s.u s.v*s.v*(n*s.K)

theorem orbit (k : ℕ) :
    (s.walk k).1^2-discr s.u s.v*(s.walk k).2^2=4*s.v^3*s.u^3*n^2 ∧
    s.modulus ∣ (s.walk k).1-X n s.u s.v s.c ∧
    s.modulus ∣ (s.walk k).2-Y s.v s.a s.b := by
  induction k with
  | zero =>
    simp only [walk,sub_self,dvd_zero,and_true]
    exact s.start.row.norm s.start.dn s.frame
  | succ k ih =>
    obtain ⟨d,r,t⟩ := move _ (s.walk k).1 (s.walk k).2 _ _ s.norm s.hU s.hV
    simp only [walk]
    refine ⟨d.trans ih.1, ?_, ?_⟩
    · simpa only [sub_add_sub_cancel,modulus] using dvd_add r ih.2.1
    simpa only [sub_add_sub_cancel,modulus] using dvd_add t ih.2.2

theorem signs :
    0< ell s.u s.v ∧ 0< discr s.u s.v ∧ s.modulus≠0 := by
  have l := ell_ne _ _ s.neg s.pos
  have vp := s.pos
  have kn := s.kn
  have hn := s.nz
  exact ⟨l,mul_pos vp l,by unfold modulus; positivity⟩

#print axioms orbit
#print axioms signs

end Seed

end ThreeCubesResearch.PellGrid
