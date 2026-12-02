import NormalizedSections

/-! For every admissible integer n there is an exact three-cube rational
representation in which each of the three numerators is separately coprime
to the common denominator. The denominator may also avoid any prescribed
finite set of primes. -/

namespace ThreeCubesResearch.NonflexCenters

open CubicPath FiniteDenominators FlexAvoidance SecantCenters NormalizedSections
open SeedCoefficients (rows)
open SumOfThreeCubes Polynomial

set_option maxHeartbeats 1200000 in
theorem coprime_curve (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    : CoprimeCurve n := by
  by_cases hcube : ∃ z : ℤ, n=z^3
  · obtain ⟨z,rfl⟩ := hcube
    let P : Point ℤ := ![z,0,0,1]
    let F : Point ℤ[X] := fun i => Polynomial.C (P i)
    refine ⟨F,P,P,1,1,one_ne_zero,one_ne_zero,one_ne_zero,one_ne_zero,isCoprime_one_left,
      ?_,?_,?_,?_⟩
    · intro t; simp [F,P,On,atParam]
    · funext i; simp [F,atParam,scale]
    · funext i; simp [F,atParam,scale]
    · simpa [F,P] using (isCoprime_one_left (x:=((numeratorProduct F).map (Int.castRingHom ℚ))))
  have hn0 : n≠0 := fun he => hcube ⟨0,by simpa using he⟩
  let M : ℤ := if n%9=0 then 1 else 3
  obtain ⟨j,s,hs,seed⟩ : ∃ (j : Fin 5) (s : ℤ), s≠0 ∧
      OnPath n M (lifted (fun i => poly (rows j i)) n s) := by
    by_cases h9 : n%9=0
    · exact ⟨1,1,one_ne_zero,by simpa [M,h9] using seed_path_any n⟩
    · simpa [M,h9] using seed_path n hn h9
  let A := lifted (fun i => poly (rows j i)) n s
  obtain ⟨P,e,a,he,ha,hA,A0,A1,hP,hPd⟩ := seed
  let u := (P 3).natAbs
  have hu : 0<u := Int.natAbs_pos.mpr hPd
  obtain ⟨k,d,t,hd,ht,hkd,rich⟩ : ∃ k d t : ℤ, d≠0 ∧ t≠0 ∧ n*d^3=9*k ∧
      OnPath n u (richCurve k t d) := by
    by_cases h9 : n%9=0
    · obtain ⟨t,ht,h⟩ := richmond_path_nine (n/9) u hu
      have heq : 9*(n/9)=n := by omega
      rw [heq] at h
      exact ⟨n/9,1,t,one_ne_zero,ht,by simpa using heq.symm,h⟩
    · have hm3 : IsCoprime (3:ℤ) (u:ℤ) := by
        have hp3 : IsCoprime (3:ℤ) (P 3) := by simpa [M,h9] using hP
        rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast]
        exact Int.isCoprime_iff_gcd_eq_one.mp hp3
      obtain ⟨t,ht,h⟩ := richmond_path n u hu hm3
      exact ⟨3*n,3,t,by decide,ht,by ring,h⟩
  let B := richCurve k t d
  obtain ⟨Q,f,b,hf,hb,hB,B0,B1,hQ,hQd⟩ := rich
  have hcop : IsCoprime (Q 3) (P 3) := by
    apply IsCoprime.symm
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast] at hQ
    exact Int.isCoprime_iff_gcd_eq_one.2 hQ
  obtain ⟨c,v,hc,hv,h0,h1⟩ := chord_endpoints A B P Q hcube he ha hf hb hA A0 A1 hPd hB B0 B1 hQd
  exact SecantCenters.curve_of_secants A B (swap Q) (swap P) hc hv hQd hPd hcop hA hB h0 h1
    (finite_exceptional j hn0 hs ht hd hkd)

theorem good_center (n m : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hm : m≠0) : GoodCenter n m :=
  center_of_curve hm (coprime_curve n hn)

/-- In particular there are representations with a positive denominator
coprime to an arbitrary modulus and to all three of the numerators. -/
theorem criterion (n : ℤ) :
    (∀ m : ℤ, m≠0 → ∃ a b c D : ℤ, 0<D ∧ IsCoprime D (m*a*b*c) ∧
      a^3+b^3+c^3=n*D^3) ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  constructor
  · intro h
    obtain ⟨a,b,c,D,_,hD,he⟩ := h 3 (by decide)
    apply (IntegralAtThree.criterion n).1
    have h3D : IsCoprime (3:ℤ) D := hD.of_mul_right_left.of_mul_right_left.of_mul_right_left.symm
    refine ⟨D,(show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.1 h3D,a,b,c,?_⟩
    linear_combination -he
  · intro h m hm
    obtain ⟨Q,hQ,hD,hcop⟩ := good_center n m h hm
    by_cases hp : 0<Q 3
    · exact ⟨Q 0,Q 1,Q 2,Q 3,hp,hcop,hQ⟩
    · refine ⟨-Q 0,-Q 1,-Q 2,-Q 3,by omega,?_,?_⟩
      · obtain ⟨u,v,huv⟩ := hcop
        exact ⟨-u,-v,by linear_combination huv⟩
      · unfold On at hQ
        linear_combination -hQ

end ThreeCubesResearch.NonflexCenters
