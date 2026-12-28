import Dec28MarkedVary

/-! Cancellation of the unit norm transfers the desired congruence to all future rows. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}
variable {u l F G' y m : ℤ} {Q : ℕ} {V : Vec ℤ}

def Mark (n : ℤ) (M : ℕ) (k t : ℤ) (H : Eis) :=
  ∀ {Q : ℕ} {l F G' u y d : ℤ} {V : Vec ℤ} {T : Eis},
    Seed n Q l F G' V → k ≡ l [ZMOD 16*M] → t ≡ u [ZMOD 4*M] →
    Rel M T H → Row n F G' (A n F G'*u) y d T (single n F G' u V) V →
    ell (T*single n F G' u V) ≡ d [ZMOD M]

variable {H : Eis}

theorem Seed.mark (s : Seed n P k C D U) (r : Range n P M)
    (a : D*Y=baseTop n C D t) (fr : Free P (Y^3-n))
    (fH : f (H*single n C D t U) ≡ Y^3-n [ZMOD M]) :
    Mark n M k t H := by
  intro Q l F G' u y d V T j ek et hT w
  rw [show 16*(M:ℤ)=4*(4*M) by ring] at ek
  have h := s.same j ek
  have cp : IsCoprime (k^3-n) (M:ℤ) := (s.support r).2.2.of_mul_right_right
  have ey := h.apply_y et s cp a (w.plain j.data.anonzero)
  have e := (hT.mul ((h.pair et n).symm.of_dvd (dvd_mul_left ..))).f.trans
    (fH.trans ((ey.pow 3).sub_right n))
  have free := fr.congr r ((ey.symm.pow 3).sub_right n)
  rw [w.eq] at free
  have unit : IsCoprime (M:ℤ) (T*single n F G' u V).norm :=
    CRSplit.coprime_of_prime fun p hp pm pd =>
      free p hp ((r.primes hp).mp pm) (dvd_mul_of_dvd_right pd _)
  rw [f_eq,w.eq,_root_.mul_comm (_+_),_root_.mul_comm d] at e
  exact cancel_mod unit e

theorem odd_difference (r : Range n P M) (fr : Free P (Y^3-n))
    {B : Eis} (v : Rel 2 1 B) (e : f (H*B) ≡ Y^3-n [ZMOD M]) :
    ¬2∣difference H := by
  have s := r.seven
  have pn : 2≤P := by omega
  have dm : (2:ℤ)∣(M:ℤ) := (r.primes Nat.prime_two).mpr pn
  have j := ((Rel.refl H).mul v).f.trans (e.of_dvd dm)
  rw [mul_one,f_eq] at j
  intro h
  apply fr 2 Nat.prime_two pn
  apply j.dvd_iff.mp
  exact dvd_mul_of_dvd_left (by unfold difference at h;omega) _

#print axioms Seed.mark
#print axioms odd_difference

end ThreeCubesResearch.CubicBalance
