import Dec26Image63Descent
import Dec26CubicTwo

/-! Active norm factors of prime Fermat residuals. On a pair of least denominator,
every primary generator of the prime has an odd second coordinate iff the
denominator is odd. A denominator divisible by nine forces the same divisibility
of the second coordinate. -/

namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors InertResidualDescent EisensteinCube DyadicNorm
open EisensteinResidual QuadraticAlgebra

theorem extract {p a b t : ℤ} (hp : Prime p) (big : 2<p) (hd : TwoClass p)
    (hab : IsCoprime a b) (ht : Least p t) (he : a^3+b^3=p*t^3) :
    ∃ A B L d : ℤ, IsCoprime A B ∧ ¬3∣Q A B ∧ 3∣B ∧
    IsCoprime (Q A B) L ∧ Q A B*L=p*d^3 ∧ p∣Q A B ∧
    (2∣t → 2∣B) ∧ (9∣t → 9∣B) := by
  have even : 2∣t → 2∣a+b := by
    intro h
    have d : (2:ℤ)∣(a+b)*Q a b := by
      rw [show (a+b)*Q a b=a^3+b^3 by unfold Q;ring,he]
      exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) _
    exact (inert_coprime Nat.prime_two (by decide) hab).dvd_of_dvd_mul_right d
  have hk : ¬3∣p := by unfold TwoClass at hd;omega
  by_cases hs : 3∣a+b
  · obtain ⟨s,u,v,hu,es,hv,cs,hn,cp,eq⟩ := over_three hk hab he hs
    have div := over_three_norm hp.ne_zero (concentrates_prime hp) ht hu hv cs hn cp eq
    refine ⟨a-s,s,v,u,cs,hn,by omega,cp,eq,
      by_contradiction (fun h => div (hp.coprime_iff_not_dvd.mpr h)),fun h => ?_,fun h => ?_⟩
    · have := even h
      omega
    · have du : 3∣u := by omega
      have dv : 3∣v := (Int.prime_three.dvd_or_dvd (show (3:ℤ)∣Q (a-s) s*v by
        rw [eq];exact dvd_mul_of_dvd_right (dvd_pow du (by decide)) _)).resolve_left hn
      omega
  · have div := normal_norm big hd (concentrates_prime hp) hab ht he hs
    have hq : Q (-b) (a-b)=Q a b := by unfold Q;ring
    have hc : IsCoprime (-b) (a-b) := by
      obtain ⟨i,j,h⟩ := hab
      exact ⟨-i-j,i,by linear_combination h⟩
    refine ⟨-b,a-b,a+b,t,hc,?_,normal_mod hd hs he,?_,?_,?_,fun h => ?_,fun h => ?_⟩
    · rw [hq]
      intro h
      apply hs
      apply Int.prime_three.dvd_of_dvd_pow (n:=2)
      rw [show (a+b)^2=Q a b+3*(a*b) by unfold Q;ring]
      exact dvd_add h (dvd_mul_right _ _)
    · rw [hq];exact (sum_coprime hab hs).symm
    · rw [hq];unfold Q;linear_combination he
    · rw [hq];by_contra h;exact div (hp.coprime_iff_not_dvd.mpr h)
    · have := even h
      omega
    · have d : (3:ℤ)∣(a+b)^3 :=
        ⟨p*(t/3)*t^2+a*b*(a+b),by
          have eh : t=3*(t/3) := by omega
          linear_combination he + p*t^2*eh⟩
      exact (hs (Int.prime_three.dvd_of_dvd_pow d)).elim

theorem im_eighteen {C : Eis} (co : IsCoprime C (star C)) (hn : ¬3∣C.norm)
    (hi : 3∣C.im) {w : ℤ} (hw : C.norm=w^3) : 18∣C.im := by
  have c : IsCoprime C.re C.im := by
    by_contra h
    obtain ⟨p,hp,⟨u,hu⟩,⟨v,hv⟩⟩ := common_prime h
    let K : Eis := ⟨u,v⟩
    have e : C=(p:Eis)*K := by ext <;> simp [K,hu,hv]
    have ne : (p:Eis)∣star C := by rw [e,star_mul,star_natCast];exact dvd_mul_left _ _
    have H := co.isUnit_of_dvd' (show (p:Eis)∣C from ⟨_,e⟩) ne
    have nh := isUnit_iff_norm_isUnit.mp H
    have h2 : (p:Eis).norm=(p:ℤ)^2 := by simp
    rw [h2] at nh
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit ((isUnit_pow_iff (by decide : 2≠0)).mp nh)
  have ca : IsCoprime (C.re-C.im) C.re := by
    obtain ⟨i,j,h⟩ := c
    exact ⟨-j,i+j,by linear_combination h⟩
  have eq : Q (C.re-C.im) C.re=C.norm := by rw [norm_formula];unfold Q;ring
  have na : ¬3∣C.re-C.im := by
    intro h
    apply hn
    rw [norm_formula]
    exact dvd_add (dvd_sub (dvd_pow (by omega) (by decide : 2≠0))
      (dvd_mul_of_dvd_right hi _)) (dvd_pow hi (by decide))
  obtain ⟨x,y,hx,hy⟩ := parametrized ca
    (Int.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣Q (C.re-C.im) C.re by rw [eq];exact hn))
    (show (C.re-C.im)%3=C.re%3 by omega) na (eq.trans hw)
  have si : C.im=imagCube x y := by omega
  have n : ¬3∣x+y := by
    intro h
    apply na
    rw [hx]
    exact ⟨(x+y)^2/3*(x+y)-x^2*y-x*y^2-x*y^2-x*y*(x-y),by
      have dv : (x+y)^2=3*((x+y)^2/3) := Int.mul_ediv_cancel' (dvd_pow h (by decide)) |>.symm
      unfold realCube imagCube
      linear_combination (x+y)*dv⟩
  have three : 3∣x*y*(x-y) := by
    by_cases h : 3∣x
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    by_cases h' : 3∣y
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' _) _
    have hx : x%3=1 ∨ x%3=2 := by omega
    have hy : y%3=1 ∨ y%3=2 := by omega
    apply dvd_mul_of_dvd_right
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> omega
  obtain ⟨k,hk⟩ := three
  have nine : 9∣C.im := ⟨k,by unfold imagCube at si;linear_combination si+3*hk⟩
  have six := cube_case co hn hi hw
  omega

theorem factor_primary {p : ℤ} (hp : Prime p) (A C : Eis)
    (ha : A.norm=p) (hd : p ∣ C.norm) :
    ∃ B : Eis, C=A*B ∨ C=star A*B := by
  have pr := prime_of_norm (z:=A) (ha.symm ▸ hp)
  have dv : A ∣ C * star C := by
    rw [← algebraMap_norm_eq_mul_star]
    obtain ⟨d,hd⟩ := hd
    rw [hd,←ha,map_mul,algebraMap_norm_eq_mul_star]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rcases pr.dvd_or_dvd dv with ⟨B,hB⟩|⟨B,hB⟩
  · exact ⟨B,Or.inl hB⟩
  · exact ⟨star B,Or.inr (by simpa only [star_star,star_mul'] using congrArg star hB)⟩

theorem quotient {p L d : ℤ} (hp : Prime p) {A B : Eis}
    (co : IsCoprime (A*B) (star (A*B))) (hn : ¬3∣(A*B).norm)
    (hi : 3∣(A*B).im) (cp : IsCoprime (A*B).norm L)
    (he : (A*B).norm*L=p*d^3) (ha : A.norm=p) (hi' : 3∣A.im) :
    (2∣(A*B).im → 2∣A.im) ∧ (9∣(A*B).im → 9∣A.im) := by
  rw [map_mul,ha] at hn cp he
  have nb : ¬3∣B.norm := fun h => hn (dvd_mul_of_dvd_right h _)
  have nA : ¬3∣A.norm := fun h => hn (dvd_mul_of_dvd_left (ha ▸ h) _)
  have c := (co.of_isCoprime_of_dvd_left (show B ∣ A*B by exact dvd_mul_left _ _))
  have c' : IsCoprime B (star B) :=
    c.of_isCoprime_of_dvd_right (by rw [star_mul];exact dvd_mul_right _ _)
  have cL := cp.of_isCoprime_of_dvd_left (show B.norm∣p*B.norm by exact dvd_mul_left _ _)
  obtain ⟨w,hw⟩ := cube_of_coprime cL (show B.norm*L=d^3 by
    apply mul_left_cancel₀ hp.ne_zero;linear_combination he)
  have ib := im_eighteen c' nb (im_cancel hi' hi nA) hw
  have r3 : ¬3∣B.re := by
    intro h
    apply nb
    rw [norm_formula]
    exact dvd_add (dvd_sub (dvd_pow h (by decide)) (dvd_mul_of_dvd_left h _))
      (dvd_pow (by omega) (by decide : 2≠0))
  have r2 : ¬2∣B.re := by
    intro h
    have h' : (2:ℤ)∣B.im := by omega
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := h'
    let Z : Eis := ⟨u,v⟩
    have e : B=2*Z := by ext <;> simp [Z,re_mul,im_mul,hu,hv]
    have H := c'.isUnit_of_dvd' (show (2:Eis)∣B from ⟨_,e⟩)
      (show (2:Eis)∣star B by rw [e,star_mul,star_ofNat];exact dvd_mul_left _ _)
    have hh := isUnit_iff_norm_isUnit.mp H
    norm_num [norm_formula,Int.isUnit_iff] at hh
  have ix : (A*B).im=A.im*B.re+(A.re-A.im)*B.im := by rw [im_mul];ring
  have ix' : 18∣(A*B).im-A.im*B.re := by
    rw [ix,add_sub_cancel_left];exact dvd_mul_of_dvd_right ib _
  constructor
  · intro h
    exact (Int.prime_two.dvd_or_dvd (show (2:ℤ)∣A.im*B.re by omega)).resolve_right r2
  · intro h
    exact ((Int.prime_three.coprime_iff_not_dvd.mpr r3).pow_left (m:=2)).dvd_of_dvd_mul_right
      (show (3:ℤ)^2∣A.im*B.re by norm_num;omega)

end ThreeCubesResearch.PrimeImage
