import Dec27DicksonIntegral
import Mathlib.Data.Nat.Factorization.Induction

/-! An integral product with a local choice of units. -/
namespace ThreeCubesResearch.Dickson
open TotalSumSpectralStrip GUCone.Approx
variable {n S m : ℤ}

theorem cubic_mod {m a b x y : ℤ} (e : a ≡ x [ZMOD m]) (f : b ≡ y [ZMOD m]) (S : ℤ) :
    cubic S a b ≡ cubic S x y [ZMOD m] :=
  ((e.pow 3).add (f.pow 3)).add ((((Int.ModEq.refl S).sub e).sub f).pow 3)

theorem Local.modnat (loc : Local n S) (M : ℕ) (nz : M≠0) :
    ∃ x y : ℤ, cubic S x y ≡ n [ZMOD (M:ℤ)] := by
  induction M using Nat.recOnPrimePow with
  | zero => contradiction
  | one => exact ⟨0,0,Int.modEq_iff_dvd.mpr (by simp)⟩
  | prime_pow_mul a p k hp nd _ ih =>
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u,v,h⟩ := loc p
    let f : ℤ_[p] →+* ZMod (p^k) := PadicInt.toZModPow k
    have eq : cubic S (↑(f u).val) (↑(f v).val) ≡ n [ZMOD (↑(p^k:ℕ):ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff ..).mp
      unfold cubic at *
      push_cast
      rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
      simpa using congrArg f h
    obtain ⟨x,y,hxy⟩ := ih (right_ne_zero_of_mul nz)
    have c : IsCoprime (↑(p^k:ℕ):ℤ) (a:ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
      exact (hp.coprime_iff_not_dvd.mpr nd).pow_left k
    obtain ⟨X,Xp,Xa⟩ := crt c (f u).val x
    obtain ⟨Y,Yp,Ya⟩ := crt c (f v).val y
    refine ⟨X,Y,Int.modEq_iff_dvd.mpr ?_⟩
    rw [Nat.cast_mul]
    exact c.mul_dvd ((cubic_mod Xp Yp S).trans eq).dvd ((cubic_mod Xa Ya S).trans hxy).dvd

theorem Local.modint (loc : Local n S) (m : ℤ) (hm : m≠0) :
    ∃ a b c : ℤ, a+b+c=2*S ∧ 3*a*b*c ≡ S^3-n [ZMOD m] := by
  obtain ⟨x,y,h⟩ := loc.modnat m.natAbs (by omega)
  have hh : cubic S x y ≡ n [ZMOD m] := h.of_dvd (by simp)
  refine ⟨S-x,S-y,x+y,by ring,?_⟩
  have u := (Int.ModEq.refl (S^3)).sub hh
  rw [show S^3-cubic S x y=3*(S-x)*(S-y)*(x+y) by unfold cubic;ring] at u
  exact u

structure Seed (n S m a b c d e f : ℤ) : Prop where
  prod : 3*a*b*c = S^3-n
  non : S^3-n ≠ 0
  sum : d*a+e*b+f*c = 2*S
  unit : d*e*f ≡ 1 [ZMOD m]

theorem Local.seed (loc : Local n S) (hm : m≠0) (nz : S^3-n ≠ 0) :
    ∃ a b c d e f : ℤ, Seed n S m a b c d e f := by
  obtain ⟨x,y,z,es,ep⟩ := loc.modint (3*((S^3-n)*m)) (mul_ne_zero (by decide) (mul_ne_zero nz hm))
  obtain ⟨t,ht⟩ := ep.symm.dvd
  let D := 1+3*m*t
  have eq : 3*x*y*z=(S^3-n)*D := by unfold D;linear_combination ht
  have hD : D≠0 := by unfold D; rw [mul_assoc]; omega
  have cp : IsCoprime D 3 := ⟨1,-m*t,by unfold D;ring⟩
  have dv : D ∣ x*y*z := cp.dvd_of_dvd_mul_left
    ⟨S^3-n,by linear_combination eq⟩
  obtain ⟨g,f,hg,⟨c,hc⟩,df⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  obtain ⟨d,e,⟨a,ha⟩,⟨b,hb⟩,de⟩ := exists_dvd_and_dvd_of_dvd_mul hg
  refine ⟨a,b,c,d,e,f,?_,nz,?_,?_⟩
  · apply mul_right_cancel₀ hD
    rw [←eq,df,de,ha,hb,hc]
    ring
  · rw [←ha,←hb,←hc,es]
  · rw [←de,←df]
    exact Int.modEq_iff_dvd.mpr ⟨-3*t,by unfold D;ring⟩

#print axioms Local.seed
end ThreeCubesResearch.Dickson
