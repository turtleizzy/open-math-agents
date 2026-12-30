import Dec30PellGridChart
import Dec30PellGridResidue

/-! The finite-field test depends only on the orbit exponent modulo the local order. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed
variable (s : Seed n P)

structure Good (p : ℕ) : Prop where
  prime : p.Prime
  two : (2:ZMod p) ≠ 0
  three : IsCoprime 3 (p:ℤ)
  vp : (s.v:ZMod p)≠0
  lp : (ell s.u s.v:ZMod p)≠0

def Period (p m : ℕ) :=
  ∀ k t, m ∣ t →
    ((s.walk (k+t)).1:ZMod p)=(s.walk k).1 ∧
    ((s.walk (k+t)).2:ZMod p)=(s.walk k).2

theorem period_of_root {F : Type*} [Field F] {p m : ℕ} [CharP F p]
    (r : F) (hr : r^2=(discr s.u s.v:F)) (hr' : (2:F)*r≠0)
    (per : s.lambda r ^ m=1) : s.Period p m := by
  intro k t h
  have reduce {x y : ℤ} (e : (x:F)=y) : (x:ZMod p)=y := by
    have z : (p:ℤ) ∣ x-y :=
      (CharP.intCast_eq_zero_iff F p _).mp (by simp [e])
    simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr z
  have z := s.periodic r hr hr' per h (k:=k)
  exact ⟨reduce z.1,reduce z.2⟩

def Hit (p : ℕ) (t : ℤ) (k : ℕ) : Prop :=
  ∀ A B C D : ℤ, A+B+C=n →
    (X n s.u s.v C:ZMod p)=(s.walk k).1 →
    (Y s.v A B:ZMod p)=(s.walk k).2 → Check p t A B C D

variable {s} {p m k j : ℕ} {t : ℤ}

theorem Hit.add (h : s.Hit p t k) (w : s.Period p m) (i : m ∣ j) :
    s.Hit p t (k+j) := by
  intro A B C D e x y
  exact h A B C D e (x.trans (w k j i).1) (y.trans (w k j i).2)

#print axioms period_of_root
#print axioms Hit.add

end Seed

end ThreeCubesResearch.PellGrid
