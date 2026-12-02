import ResidualNormCover
import ResidualSplitSupport

/-! Split prime coefficients 2p with 2 a cubic nonresidue modulo p. A norm
cover modulo six and infinite descent exclude 362 and 398 at every height. -/

namespace ThreeCubesResearch.EvenSplitResidual
open EisensteinResidual EisensteinCube InertResidualFactors InertResidualDescent
open ResidualNormCover CubeFreeResidual

private theorem odd_pair {a b u p : ℤ} (cop : IsCoprime a b) (eq : a^3+b^3=2*p*u^3) :
    ¬2∣a ∧ ¬2∣b := by
  have eq2 := congrArg (fun v:ℤ=>(v:ZMod 2)) eq
  push_cast at eq2
  have zeros : ∀ a b : ZMod 2, a^3+b^3=0 → a=b := by decide +kernel
  have H := zeros (a:ZMod 2) (b:ZMod 2) (by simpa [show (2:ZMod 2)=0 by decide] using eq2)
  have same : (2:ℤ)∣a ↔ (2:ℤ)∣b := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).symm.trans
    ((show (a:ZMod 2)=0 ↔ (b:ZMod 2)=0 by rw [H]).trans (ZMod.intCast_zmod_eq_zero_iff_dvd b 2))
  exact ⟨fun h => Int.prime_two.not_isUnit (cop.isUnit_of_dvd' h (same.mp h)),
    fun h => Int.prime_two.not_isUnit (cop.isUnit_of_dvd' (same.mpr h) h)⟩

private theorem good_norm {p : ℕ} (pp : p.Prime) (big : 3<p)
    {d : Eis} (hd : d.norm=p) (first : Excludes (red d)) (second : Excludes (red (star d)))
    {a b u : ℤ} (cop : IsCoprime a b) (am : ¬3∣a) (bm : ¬3∣b) (um : ¬3∣u)
    (eq : a^3+b^3=2*(p:ℤ)*u^3) : IsCoprime (2*(p:ℤ)) (Q a b) := by
  have p3 : ¬(3:ℤ)∣p := by
    intro h; have dv : 3∣p := by exact_mod_cast h
    rcases (Nat.dvd_prime pp).mp dv with a|a <;> omega
  have m3 : ¬(3:ℤ)∣2*(p:ℤ) := by simpa [Int.prime_three.dvd_mul] using p3
  obtain ⟨ab3,sum3,n3⟩ := three_units am bm um m3 eq
  have two : IsCoprime (2:ℤ) (Q a b) := inert_coprime (p:=2) Nat.prime_two (by decide) cop
  apply two.mul_left
  apply (Nat.prime_iff_prime_int.mp pp).coprime_iff_not_dvd.2
  rintro ⟨V,hV⟩
  have E : (a+b)*Q a b=2*(p:ℤ)*u^3 := by unfold Q; linear_combination eq
  have D : (2:ℤ)∣a+b := two.dvd_of_dvd_mul_right ⟨(p:ℤ)*u^3,by linear_combination E⟩
  obtain ⟨T,hT⟩ := D
  have tc := (sum_coprime cop sum3).of_isCoprime_of_dvd_left (show T∣a+b from ⟨2,by rw [hT];ring⟩)
  have vc := tc.of_isCoprime_of_dvd_right (show V∣Q a b from ⟨p,by rw [hV];ring⟩)
  have P : V*T=u^3 := by
    apply mul_left_cancel₀ (show 2*(p:ℤ)≠0 by exact mul_ne_zero (by decide) (by exact_mod_cast pp.ne_zero))
    rw [hV,hT] at E; linear_combination E
  obtain ⟨w,hw⟩ := cube_of_coprime vc.symm P
  obtain ⟨oa,ob⟩ := odd_pair cop eq
  exact exclude_norm pp hd first second cop n3 am ab3 oa ob (hV.trans (by rw [hw]))

theorem no_primitive {p : ℕ} (pp : p.Prime) (big : 3<p) (nc : ∀ x : ZMod p, x^3≠2)
    {d : Eis} (hd : d.norm=p) (first : Excludes (red d)) (second : Excludes (red (star d)))
    (a b u : ℤ) (cop : IsCoprime a b) (am : ¬3∣a) (bm : ¬3∣b) (um : ¬3∣u) :
    a^3+b^3≠2*(p:ℤ)*u^3 := by
  intro eq
  have p3 : ¬(3:ℤ)∣p := by
    intro h; have dv : 3∣p := by exact_mod_cast h
    rcases (Nat.dvd_prime pp).mp dv with a|a <;> omega
  have m3 : ¬(3:ℤ)∣2*(p:ℤ) := by simpa [Int.prime_three.dvd_mul] using p3
  generalize N : u.natAbs=n at *
  induction n using Nat.strong_induction_on generalizing a b u with
  | h n ih =>
    have mq := good_norm pp big hd first second cop am bm um eq
    obtain ⟨x,y,h,c,xx,yy,hh,E,B⟩ := smaller_of_concentration (show (2:ℤ)<2*(p:ℤ) by omega)
      m3 mq (TwoPrimeConcentration.concentrates pp (by omega) nc) cop am bm um eq
    exact ih _ (B.trans_eq N) x y h c xx yy hh E rfl

theorem exclude {n x y z u : ℤ} {m p : ℕ} (hn : n≡3 [ZMOD 9] ∨ n≡6 [ZMOD 9])
    (pp : p.Prime) (big : 3<p) (nc : ∀ x : ZMod p, x^3≠2)
    {d : Eis} (hd : d.norm=p) (first : Excludes (red d)) (second : Excludes (red (star d)))
    (free : CubeFree m) (rep : x^3+y^3+z^3=n) (thue : z^3+(m:ℤ)*u^3=n) : m≠2*p := by
  intro hm
  obtain ⟨xx,yy,uu,_,_⟩ := RamifiedResidualCofactors.residues hn rep thue
  obtain ⟨_,a,b,v,_,_,_,cop,am,bm,um,eq⟩ := InertResidual114.primitive free xx yy uu
    (show x^3+y^3=(m:ℤ)*u^3 by linear_combination rep-thue)
  exact no_primitive pp big nc hd first second a b v cop am bm um (by simpa [hm] using eq)

set_option maxRecDepth 15000

private theorem p181 : Nat.Prime 181 := by decide +kernel
private theorem p199 : Nat.Prime 199 := by decide +kernel
private theorem cubic181 : ∀ x : ZMod 181, x^3≠2 := by decide +kernel
private theorem cubic199 : ∀ x : ZMod 199, x^3≠2 := by decide +kernel

theorem not362or398 {n x y z u : ℤ} {m : ℕ} (hn : n≡3 [ZMOD 9] ∨ n≡6 [ZMOD 9])
    (free : CubeFree m) (rep : x^3+y^3+z^3=n) (thue : z^3+(m:ℤ)*u^3=n) :
    m≠362 ∧ m≠398 := by
  constructor
  · exact exclude hn p181 (by decide) cubic181 (d:=⟨4,15⟩) (by decide) (by exact four_three)
      (by exact one_three) free rep thue
  · exact exclude hn p199 (by decide) cubic199 (d:=⟨13,15⟩) (by decide) (by exact one_three)
      (by exact four_three) free rep thue

private theorem candidates : (List.range 425).all (fun m =>
    decide (m<362) || decide (m=362) || decide (m=398) || !JoinedResidualSieve.possible m)=true := by decide +kernel

theorem cofactor_ge_425 {x y z u : ℤ} {m : ℕ} (free : CubeFree m)
    (rep : x^3+y^3+z^3=114) (thue : z^3+(m:ℤ)*u^3=114) : 425≤m := by
  by_contra! small
  have hit := List.all_eq_true.mp candidates m (List.mem_range.mpr small)
  have lo := ResidualSplitSupport.cofactor_ge_362 free rep thue
  have N := not362or398 (Or.inr (by decide)) free rep thue
  simp_all [JoinedResidualSieve.necessary rep thue] <;> omega

end ThreeCubesResearch.EvenSplitResidual
