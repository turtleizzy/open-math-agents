import NonflexCenters
import SmallTangentDirections

/-! Uniform binary cubic denominator forms for admissible targets. The
coefficients depend on the target, while the degree is always three. -/

namespace ThreeCubesResearch.BinaryFamilies

open CubicPath TangentPencil TangentLifts SmallTangentDirections NonflexCenters
open SumOfThreeCubes

private theorem coprime_six (a : ℤ) (h2 : ¬2 ∣ a) (h3 : ¬3 ∣ a) : IsCoprime a 6 :=
  ((show Prime (2:ℤ) by norm_num).coprime_iff_not_dvd.2 h2).symm.mul_right
    ((show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.2 h3).symm

private theorem split_six (F G : ℤ) (h4 : ¬4 ∣ F) (h9 : ¬9 ∣ F) (hG : 2 ∣ F → 2 ∣ G) :
    ∃ g h f q : ℤ, g*h=6 ∧ F=g*f ∧ 3*G=g*q ∧ IsCoprime f 6 := by
  by_cases h2 : 2 ∣ F <;> by_cases h3 : 3 ∣ F
  · have h := hG h2
    refine ⟨6,1,F/6,G/2,by decide,by omega,by omega,coprime_six _ (by omega) (by omega)⟩
  · have h := hG h2
    exact ⟨2,3,F/2,3*(G/2),by decide,by omega,by omega,coprime_six _ (by omega) (by omega)⟩
  · exact ⟨3,2,F/3,G,by decide,by omega,rfl,coprime_six _ (by omega) (by omega)⟩
  · exact ⟨1,6,F,3*G,by decide,by ring,by ring,coprime_six _ h2 h3⟩

theorem primitive_directions (n : ℤ) (P : Point ℤ) (hp : On n P)
    (hprim : PrimitiveNumerators P) (hD : IsCoprime (P 3) 6)
    (hc : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc)) :
    ∃ (U V A : Point ℤ) (g h : ℤ), mix n P U=0 ∧ U 3=0 ∧ surface n U≠0 ∧ mix n P V=0 ∧
      g*h=6 ∧ third n P U=scale g A ∧ IsCoprime (A 3) 6 ∧ IsCoprime (A 3) (third n P V 3) := by
  obtain ⟨S,hs3,hs⟩ := normal_section n P hprim
  obtain ⟨U,hU,hu3,h4,h9,hG⟩ := SmallTangentDirections.choose n P S hs hs3
  obtain ⟨g,h,f,q,hgh,hF,hq,h6⟩ := split_six (surface n U) (mix n U P) h4 h9 hG
  let A : Point ℤ := fun i => f*P i-q*U i
  have hA : third n P U=scale g A := by
    funext i
    simp only [third,A,scale,hF,hq]; ring
  have hA3 : IsCoprime (A 3) 6 := by simpa [A,hu3] using h6.mul_left hD
  have htwo : ¬2 ∣ A 3 := (show Prime (2:ℤ) by norm_num).coprime_iff_not_dvd.1
    (show IsCoprime (A 3) (2*3) from hA3).of_mul_right_left.symm
  have hthree : ¬3 ∣ A 3 := (show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.1
    (show IsCoprime (A 3) (2*3) from hA3).of_mul_right_right.symm
  let M := (A 3).natAbs
  have hM : M≠0 := Int.natAbs_ne_zero.mpr (fun e => htwo (e ▸ dvd_zero _))
  have h5 (p : ℕ) (hpM : p ∈ M.primeFactors) : 5 ≤ p := by
    have hpd : (p:ℤ) ∣ A 3 := Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_primeFactors hpM)
    have hprime := Nat.prime_of_mem_primeFactors hpM
    by_contra! hl
    interval_cases p <;> contradiction
  obtain ⟨V,hV,hUV⟩ := away n P S M hM h5 hs hp hc
  refine ⟨U,V,A,g,h,hU,hu3,fun e => h4 (e ▸ dvd_zero _),hV,hgh,hA,hA3,?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast] at hUV
  exact Int.isCoprime_iff_gcd_eq_one.2 hUV

private theorem primitive_family (n : ℤ) (P : Point ℤ) (hp : On n P)
    (hprim : PrimitiveNumerators P) (hD : IsCoprime (P 3) 6)
    (hc : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc)) : BinaryFamily n := by
  obtain ⟨U,V,A,g,h,hU,_,_,hV,hgh,hA,h6,hc'⟩ := primitive_directions n P hp hprim hD hc
  exact of_tangents hp hU hV hgh hA h6 hc'

private theorem of_integral {n : ℤ} (hn : IsSumOfThreeCubes n) : BinaryFamily n := by
  obtain ⟨a,b,c,h⟩ := hn
  let A : Point ℤ := ![a,b,c,1]
  refine ⟨A,0,0,0,?_,isCoprime_one_left⟩
  intro u v
  simp [On,atBinary,A]; linear_combination -u^9*h

/-- A common prime in the three numerators can be removed from the target
as a cube. The reduced target remains admissible and has smaller absolute value. -/
theorem smaller_target (b : ℤ) (P : Point ℤ) (hb0 : b≠0) (hP : On b P)
    (h6 : IsCoprime (P 3) 6) (hc : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc))
    (hprim : ¬PrimitiveNumerators P) :
    ∃ q t : ℤ, b=q^3*t ∧ t.natAbs<b.natAbs ∧ ¬(t ≡ 4 [ZMOD 9] ∨ t ≡ 5 [ZMOD 9]) := by
  unfold PrimitiveNumerators at hprim
  push Not at hprim
  obtain ⟨p,hp,hdiv⟩ := hprim
  let q : ℤ := p
  have hq : Prime q := Int.prime_iff_natAbs_prime.2 (by simpa [q] using hp)
  obtain ⟨x,hx⟩ := hdiv 0
  obtain ⟨y,hy⟩ := hdiv 1
  obtain ⟨z,hz⟩ := hdiv 2
  change P 0=q*x at hx
  change P 1=q*y at hy
  change P 2=q*z at hz
  have hqD : IsCoprime q (P 3) := hq.coprime_iff_not_dvd.2 (by
    intro hd
    obtain ⟨u,v,he⟩ := hc 0
    exact hq.not_dvd_one (he ▸ dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right (hdiv 0) _)))
  have hcubes : IsCoprime (q^3) (P 3^3) := hqD.pow_left.pow_right
  have hq3 : q^3 ∣ b := hcubes.dvd_of_dvd_mul_left (by
    refine ⟨x^3+y^3+z^3,?_⟩
    unfold On at hP; rw [hx,hy,hz] at hP
    linear_combination -hP)
  obtain ⟨t,ht⟩ := hq3
  have ht0 : t≠0 := fun e => hb0 (by simp [ht,e])
  have hsmall : t.natAbs<b.natAbs := by
    rw [ht,Int.natAbs_mul,Int.natAbs_pow]
    have hp1 : 1<p^3 := one_lt_pow₀ hp.one_lt (by decide)
    have htpos := Int.natAbs_pos.mpr ht0
    simpa [q] using (Nat.mul_lt_mul_of_pos_right hp1 htpos)
  have hroot : x^3+y^3+z^3=t*P 3^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hq.ne_zero)
    unfold On at hP; rw [hx,hy,hz,ht] at hP
    linear_combination hP
  have hmod' : ¬(t ≡ 4 [ZMOD 9] ∨ t ≡ 5 [ZMOD 9]) := by
    apply (IntegralAtThree.criterion t).1
    have hp3 := (show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.1
      (show IsCoprime (P 3) (2*3) from h6).of_mul_right_right.symm
    exact ⟨P 3,hp3,x,y,z,by linear_combination -hroot⟩
  exact ⟨q,t,ht,hsmall,hmod'⟩

/-- The coefficient vectors give four binary cubics. At every integer pair
the first three cubes sum to n times the last cube, and no prime divides
both endpoint denominators. -/
theorem of_admissible (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) : BinaryFamily n := by
  suffices go : ∀ k : ℕ, ∀ b : ℤ, b.natAbs=k →
      ¬(b ≡ 4 [ZMOD 9] ∨ b ≡ 5 [ZMOD 9]) → BinaryFamily b from go _ n rfl hn
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro b hb hmod
    by_cases hb0 : b=0
    · subst b; exact of_integral ⟨0,0,0,by norm_num⟩
    obtain ⟨P,hP,hPd,hcop⟩ := good_center b 6 hmod (by decide)
    have hc (i : Fin 3) : IsCoprime (P 3) (P i.castSucc) := by
      fin_cases i
      · exact hcop.of_mul_right_left.of_mul_right_left.of_mul_right_right
      · exact hcop.of_mul_right_left.of_mul_right_right
      · exact hcop.of_mul_right_right
    have h6 : IsCoprime (P 3) 6 := hcop.of_mul_right_left.of_mul_right_left.of_mul_right_left
    by_cases hprim : PrimitiveNumerators P
    · exact primitive_family b P hP hprim h6 hc
    obtain ⟨q,t,ht,hsmall,hmod'⟩ := smaller_target b P hb0 hP h6 hc hprim
    rw [ht]
    exact scale_target (ih _ (hsmall.trans_eq hb) t rfl hmod') q

end ThreeCubesResearch.BinaryFamilies
