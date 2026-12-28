import Dec28BalanceSeed
import Dec27TransferAxis

/-! The normalized root at the split part and the separate modulus four. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid CRSplit

variable {n k C D e : ℤ}

theorem Frame.residue (f : Frame n k C D e) :
    e*C ≡ 9*k^4 [ZMOD k^3-n] :=
  Int.modEq_iff_dvd.mpr ⟨8*k,by linear_combination -f.c⟩

theorem Frame.reduce (f : Frame n k C D e) (he : IsCoprime (k^3-n) e)
    (u : ℤ) (hu : e*u^2=k^4) :
    IsCoprime (k^3-n) C ∧ ∃ r : ℤ, k^3-n∣C+3*r^2 := by
  have c : IsCoprime (k^3-n) (9*k^4) :=
    (show IsCoprime (k^3-n) 9 by simpa using f.split.three.pow_right (n:=2)).mul_right
      f.cop.pow_right
  have cp := ResidualTransfer.cop_mod c f.residue.symm
  obtain ⟨j,hj⟩ := f.split.sqrt
  obtain ⟨v,hv⟩ := hj.symm.dvd
  refine ⟨cp.of_mul_right_right,u*j,he.dvd_of_dvd_mul_left ⟨3*k^4*v-8*k,?_⟩⟩
  linear_combination f.c + 3*j^2*hu + 3*k^4*hv

theorem four {d : ℤ} (hc : IsCoprime 4 C) (he : D=4*d)
    (h : IsCoprime d C ∧ ∃ z : ℤ, d∣C+3*z^2)
    (hd : IsCoprime d 4) (x : ℤ) (hx : 4∣C+3*x^2) :
    IsCoprime D C ∧ ∃ z : ℤ, D∣C+3*z^2 := by
  obtain ⟨c,y,hy⟩ := h
  obtain ⟨r,er,fr⟩ := NormLift.crt hd y x
  rw [he]
  exact ⟨hc.mul_left c,r,hd.symm.mul_dvd ((((fr.pow 2).mul_left 3).add_left C).dvd_iff.mp hx)
    ((((er.pow 2).mul_left 3).add_left C).dvd_iff.mp hy)⟩

#print axioms Frame.reduce
#print axioms four

end ThreeCubesResearch.CubicBalance
