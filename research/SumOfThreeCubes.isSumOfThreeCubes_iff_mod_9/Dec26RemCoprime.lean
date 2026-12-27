import Dec26RemDiff

/-! The cofactor and third coordinate are always coprime at quartic roots. -/
namespace ThreeCubesResearch.CuspRem

variable {N a b c e s : ℤ}

private theorem force_zero {p F r z d u v w : ℤ}
    (hp : Prime p) (h3 : ¬p∣3) (hf : p∣F) (hz : p∣z)
    (he : 3*F+s*d^2+12*z^3=F*r)
    (hh : 9*s^2+d^2+2*s*d*u+36*z^2*v=F*w) : p∣s := by
  by_contra hs
  have hd : p∣d := by
    have ht : p∣s*d^2 := by
      rw [show s*d^2=F*(r-3)-12*z^3 by linear_combination he]
      exact dvd_sub (hf.mul_right _) ((dvd_pow hz (by decide : 3≠0)).mul_left _)
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ht).resolve_left hs)
  have h9 : p∣9*s^2 := by
    rw [show 9*s^2=F*w-d^2-2*s*d*u-36*z^2*v by linear_combination hh]
    exact dvd_sub (dvd_sub (dvd_sub (hf.mul_right _) (dvd_pow hd (by decide)))
      ((hd.mul_left _).mul_right _)) (((dvd_pow hz (by decide)).mul_left _).mul_right _)
  have h : p∣(3*s)^2 := by rwa [show (3*s)^2=9*s^2 by ring]
  exact (hp.dvd_mul.mp (hp.dvd_of_dvd_pow h)).elim h3 hs

theorem root_coprime (h : quartic N a b c e s=0) :
    IsCoprime (s^3-12*N) (P N a b c s) := by
  by_contra bad
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd
    (mt Int.isCoprime_iff_gcd_eq_one.mpr bad)
  have pr := Nat.prime_iff_prime_int.mp hp
  have hg : (p:ℤ)∣((s^3-12*N).gcd (P N a b c s):ℤ) := by exact_mod_cast hd
  have hf := hg.trans (Int.gcd_dvd_left _ _)
  have hz := hg.trans (Int.gcd_dvd_right _ _)
  have h3 : ¬(p:ℤ)∣3 := by
    intro hh
    have h' : p∣3 := by exact_mod_cast hh
    have ha : p=3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h'
    subst p
    norm_num at hf
    exact three_free h (Int.prime_three.dvd_of_dvd_pow (n:=3)
      ((dvd_sub_left (show (3:ℤ)∣12*N from ⟨4*N,by ring⟩)).mp hf))
  obtain ⟨u,v,w,hv⟩ := obtain_diff h
  have hs := force_zero pr h3 hf hz (quartic_eq N a b c e s) hv
  have hs' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hs
  have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hz
  have he := congrArg (Int.castRingHom (ZMod p)) h
  unfold P at hz'
  push_cast at hz'
  simp [hs'] at hz'
  simp [quartic,K,hs'] at he
  apply h3
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  linear_combination he-(N:ZMod p)*(12*a*c+(b:ZMod p)^2)^2*hz'

#print axioms root_coprime

end ThreeCubesResearch.CuspRem
