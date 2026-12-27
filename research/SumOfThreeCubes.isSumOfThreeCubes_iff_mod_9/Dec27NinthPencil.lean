import Dec27NinthCRT

/-! Monic cubic restrictions with constant coefficient divisible by any chosen modulus. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {n v L w x y z U V W : ℤ}

def uval (v L x y z : ℤ) := (turn v L^2+1)*x-2*turn v L*y+2*L*z
def vval (v L x y z : ℤ) := -L*(x^2+y^2)+2*turn v L*L*x*y+z^2

structure Pencil (n v L x y z U V W : ℤ) : Prop where
  quad : U=uval v L x y z
  lin : V=vval v L x y z
  const : F (L*(x+y)) (L*(x-y)) z-n=6*L*W

theorem Pencil.identity (h : Pencil n v L x y z U V W) (ha : Arm n v L w) (q : ℤ) :
    F (L*(x+y)+q*alpha v L) (L*(x-y)+q*beta v L) (z+q*(2*L))-n=
      6*L*(q^3+U*q^2+V*q+W) := by
  rw [h.quad,h.lin]
  have a := ha.direction
  have b := h.const
  unfold uval vval alpha beta F at *
  linear_combination q^3*a+b

theorem construct (h : Arm n v L w) (hn : allowed n) {M : ℕ} (hm : M≠0) :
    ∃ x y z U V W, Pencil n v L x y z U V W ∧ (M:ℤ)∣W := by
  have hp := h.pos
  have m : 0<(M:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have p : 0<6*L*(M:ℤ) := by positivity
  obtain ⟨x,y,z,e⟩ := h.simultaneous hn (M:=(6*L*(M:ℤ)).toNat) (by omega)
  rw [Int.toNat_of_nonneg p.le] at e
  obtain ⟨d,hd⟩ := e.symm.dvd
  exact ⟨x,y,z,_,_,M*d,⟨rfl,rfl,by rw [hd];ring⟩,dvd_mul_right ..⟩

#print axioms Pencil.identity
#print axioms construct

end ThreeCubesResearch.Ninth
