import Dec26GUConeLift
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Keeping exactly the part supported on a finite set of primes. -/
namespace ThreeCubesResearch.GUCone.Approx

def Supported (m d : ℤ) : Prop := ∀ ⦃b : ℤ⦄, IsCoprime m b → IsCoprime d b

variable {m a b c d e u v : ℤ}

theorem support_self (m : ℤ) : Supported m m := fun _ h => h

theorem support_one (m : ℤ) : Supported m 1 :=
  fun _ _ => ⟨1,0,by ring⟩

theorem coprime_factor (h : IsCoprime m b) (ha : a∣m) : IsCoprime a b := by
  obtain ⟨x,y,h⟩ := h
  obtain ⟨z,rfl⟩ := ha
  exact ⟨x*z,y,by linear_combination h⟩

theorem support_factor (h : a∣m) : Supported m a :=
  fun _ hb => coprime_factor hb h

theorem Supported.mul (ha : Supported m a) (hb : Supported m b) :
    Supported m (a*b) := fun _ h => (ha h).mul_left (hb h)

private theorem part_aux (m : ℤ) (x : ℕ) : x≠0 →
    ∃ a b : ℤ, (x:ℤ)=a*b ∧ Supported m a ∧ IsCoprime m b := by
  induction x using Nat.recOnMul with
  | zero => simp
  | one =>
    intro _
    exact ⟨1,1,by simp,support_one _,⟨0,1,by ring⟩⟩
  | prime p hp =>
    intro _
    by_cases h : (p:ℤ)∣m
    · exact ⟨p,1,by simp,support_factor h,⟨0,1,by ring⟩⟩
    refine ⟨1,p,by simp,support_one _,?_⟩
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
    exact fun hd => h (Int.natAbs_dvd_natAbs.mp (by simpa using hd))

  | mul p q hp hq =>
    intro h
    obtain ⟨a,b,hp,ha,hb⟩ := hp (left_ne_zero_of_mul h)
    obtain ⟨c,d,hq,hc,hd⟩ := hq (right_ne_zero_of_mul h)
    exact ⟨a*c,b*d,by rw [Nat.cast_mul,hp,hq];ring,ha.mul hc,hb.mul_right hd⟩

theorem part (m : ℤ) (h : a≠0) :
    ∃ b c : ℤ, a=b*c ∧ Supported m b ∧ IsCoprime m c := by
  obtain ⟨b,c,e,hb,hc⟩ := part_aux m a.natAbs (by omega)
  have hs : IsCoprime m a.sign := by
    simp [Int.isCoprime_iff_nat_coprime,Int.natAbs_sign,h]
  refine ⟨b,a.sign*c,?_,hb,hs.mul_right hc⟩
  linear_combination -(Int.sign_mul_natAbs a)+a.sign*e

theorem coprime_mod (h : a ≡ b [ZMOD m]) (hb : IsCoprime m b) : IsCoprime m a := by
  obtain ⟨x,y,eq⟩ := hb
  obtain ⟨k,hk⟩ := h.dvd
  exact ⟨x+k*y,y,by linear_combination eq-y*hk⟩

theorem cancel (hc : IsCoprime m c) (h : c*a ≡ c*b [ZMOD m]) : a ≡ b [ZMOD m] := by
  apply Int.modEq_iff_dvd.mpr
  apply hc.dvd_of_dvd_mul_left
  rw [mul_sub]
  exact h.dvd

theorem cancel_factor (ha : a≠0) (hc : IsCoprime m c)
    (h : a*c*u ≡ a*c*v [ZMOD a*m]) : u ≡ v [ZMOD m] := by
  rw [mul_assoc a c u,mul_assoc a c v] at h
  exact cancel hc (Int.ModEq.mul_left_cancel' ha h)

theorem inverse_mod (h : IsCoprime m a) : ∃ i : ℤ, a*i ≡ 1 [ZMOD m] := by
  obtain ⟨x,y,e⟩ := h
  exact ⟨y,Int.modEq_iff_dvd.mpr ⟨x,by linear_combination -e⟩⟩

theorem crt (h : IsCoprime a b) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD a] ∧ z ≡ y [ZMOD b] := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨i*a*y+j*b*x,Int.modEq_iff_dvd.mpr ⟨i*(x-y),by linear_combination -x*e⟩,
    Int.modEq_iff_dvd.mpr ⟨j*(y-x),by linear_combination -y*e⟩⟩

end ThreeCubesResearch.GUCone.Approx
