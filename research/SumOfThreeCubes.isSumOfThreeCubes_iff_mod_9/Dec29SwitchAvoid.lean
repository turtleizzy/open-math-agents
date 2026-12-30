import Dec29SwitchLift
import Dec29SwitchPrice

/-! A forbidden family of short congruences at the powers of a denominator prime. -/
namespace ThreeCubesResearch.Switch

open Stride Seven FX.Mesh RootBarrier Block

variable {n D : ℤ} {A : Vec} {T : ℕ → Vec} {E p : ℕ}

theorem forbidden (f : Fixed n D A E T) (b : Bad D A E p) (h : Pinned D A T)
    (K : ℤ) : ∃ N : ℕ, ∀ X : ℕ, N≤ X → ∀ e : ℕ, X^592510=p^e →
      ∀ w : ℕ, 0< w → X^592510∣w → Contact n D A (T w) (X^592510) → Avoid A (T w) E X K := by
  obtain ⟨L,y⟩ := h ((weight A*K)^500) (by positivity)
  refine ⟨L+(|coeff A 0|^2*K).natAbs+1,?_⟩
  intro X xl e be w wp wb r m j z nz mark u d g G k hu a c lg dv pg kz lm lj lk
  let B := X^592510
  have x : 0< X := by omega
  have bp : 0< B := pow_pos x _
  have gp : 0< g := (pow_pos x d).trans_le lg
  have small : X≤ X^592510 :=
    (pow_one X).symm.le.trans (pow_le_pow_right₀ (by omega) (by decide))
  have ql : L≤ g*B := (show L≤ X by omega).trans (small.trans (Nat.le_mul_of_pos_left B gp))
  have co : IsCoprime (g:ℤ) (B:ℤ) := by
    symm
    apply b.localCoprime be
    rw [Int.natCast_dvd,Int.natAbs_natCast]
    exact (b.prime.coprime_iff_not_dvd.mp (c.of_dvd_left b.pe))
  obtain ⟨t,r1,r2,r3⟩ := mark
  have cd : (B:ℤ)∣k-G*(t*T w 0^2) := by
    rw [show k-G*(t*T w 0^2)=(k-G*z)+G*(z-t*T w 0^2) by ring]
    exact dvd_add (by simpa only [B,Nat.cast_pow] using kz) (dvd_mul_of_dvd_right r3 _)
  have eq := f.common bp (by positivity : 0< g*B) wp (dvd_mul_left _ _) wb
  have right := right_mod r1 r2 cd
  have par := pair_parallel f bp gp c co (left_mod dv A _ _ _) right eq
  have v := short_lift pg lm lj lk A
  rw [←mul_assoc] at v
  have ne := marked_nonzero r pg nz r1 r2 lm lj
    (strict_mark (K:=K) x (by omega) rfl hu)
  exact transfer_nonzero right ne eq
    (y _ ql _ par (cheap_mark x rfl a lg v))

#print axioms forbidden

end ThreeCubesResearch.Switch
