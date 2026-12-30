import Dec30LadderTarget
import Dec30AxesPath

/-! Moduli supported at two denominator primes with a common unit coordinate. -/
namespace ThreeCubesResearch.Axes

open Stride RootBarrier Block Switch Ladder

def Smooth (p ℓ B : ℕ) := ∃ i j : ℕ, B=p^i*ℓ^j

structure Twin (D : ℤ) (A : Vec) (E p ℓ : ℕ) : Prop where
  left : Bad D A E p
  right : Bad D A E ℓ
  apart : p≠ℓ

variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

theorem Smooth.pow (s : Smooth p ℓ B) (d : ℕ) : Smooth p ℓ (B^d) := by
  obtain ⟨i,j,rfl⟩ := s
  exact ⟨i*d,j*d,by rw [mul_pow,pow_mul,pow_mul]⟩

theorem Smooth.coprime (s : Smooth p ℓ B) (f : Twin D A E p ℓ) (x : ℤ)
    (a : ¬(p:ℤ)∣x) (r : ¬(ℓ:ℤ)∣x) : IsCoprime (B:ℤ) x := by
  obtain ⟨i,j,rfl⟩ := s
  rw [Nat.cast_mul]
  exact (f.left.localCoprime (show p^i=p^i from rfl) _ a).mul_left
    (f.right.localCoprime (show ℓ^j=ℓ^j from rfl) _ r)

theorem Smooth.difference (s : Smooth p ℓ B) (f : Twin D A E p ℓ) (m : ℤ) :
    IsCoprime (B:ℤ) (A 0-D*m) := by
  apply s.coprime f
  · intro h
    have k := dvd_add h (dvd_mul_of_dvd_left f.left.pd m)
    rw [sub_add_cancel] at k
    exact f.left.pa k
  · intro h
    have k := dvd_add h (dvd_mul_of_dvd_left f.right.pd m)
    rw [sub_add_cancel] at k
    exact f.right.pa k

theorem Smooth.away (s : Smooth p ℓ B) (f : Twin D A E p ℓ)
    (c : E.Coprime g) : IsCoprime (g:ℤ) (B:ℤ) := by
  symm
  apply s.coprime f
  · rw [Int.natCast_dvd,Int.natAbs_natCast]
    exact f.left.prime.coprime_iff_not_dvd.mp (c.of_dvd_left f.left.pe)
  · rw [Int.natCast_dvd,Int.natAbs_natCast]
    exact f.right.prime.coprime_iff_not_dvd.mp (c.of_dvd_left f.right.pe)

#print axioms Smooth.difference
#print axioms Smooth.away

end ThreeCubesResearch.Axes
