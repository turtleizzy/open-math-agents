import IntegralAtThree
import SeedCoefficients
import PolynomialDenominators

/-! Polynomial families joining an affine solution to [1 : -1 : 0 : 0].
Combining them gives exact rational solutions integral at any prescribed
finite set of primes. -/

noncomputable section

namespace ThreeCubesResearch
namespace FiniteDenominators

open Polynomial CubicPath SumOfThreeCubes

def poly (coeff : List ℤ) : ℤ[X] :=
  coeff.foldl (fun f c => X*f+C c) 0

def lifted (A : Point ℤ[X]) (n s : ℤ) : Point ℤ[X] := fun i =>
  (A i).comp (C n*(C s*X)^3) * (if i=3 then C s*X else 1)

private theorem eval_lifted (A : Point ℤ[X]) (n s t : ℤ) :
    atParam (lifted A n s) t = fun i =>
    (A i).eval (n*(s*t)^3) * (if i=3 then s*t else 1) := by
  funext i
  by_cases h : i=3 <;> simp [h,atParam,lifted,eval_comp]

private theorem with_seed {A : Point ℤ[X]} {n s e j : ℤ} (he : e≠0) (hj : j≠0)
    (hs : ¬3 ∣ s) (hid : ∀ v, On v (atParam A v))
    (he0 : (A 0).eval 0 = e ∧ (A 1).eval 0 = -e ∧ (A 2).eval 0 = 0)
    (hdiv : ∀ i, j ∣ (A i).eval (n*s^3))
    (hunit : ¬3*j ∣ (A 3).eval (n*s^3)) : OnPath n 3 (lifted A n s) := by
  choose q hq using hdiv
  let Q : Point ℤ := fun i => q i * (if i=3 then s else 1)
  have hud : ¬3 ∣ q 3 := by
    rintro ⟨v,hv⟩; apply hunit; exact ⟨v,by rw [hq 3,hv]; ring⟩
  have p3 : Prime (3:ℤ) := by norm_num
  have hD : ¬3 ∣ Q 3 := by
    simpa [Q] using fun h => (p3.dvd_mul.mp h).elim hud hs
  refine ⟨Q,e,j,he,hj,?_,?_,?_,p3.coprime_iff_not_dvd.2 hD,?_⟩
  · intro t
    rw [eval_lifted]
    have h := hid (n*(s*t)^3)
    unfold On at h ⊢
    simp [atParam] at h
    simpa [mul_pow,mul_assoc,mul_left_comm,mul_comm] using h
  · rw [eval_lifted]
    funext i
    fin_cases i <;> simp [infinity,he0]
  · rw [eval_lifted]
    funext i
    simp [Q,scale,hq,mul_assoc]
  · rintro h; exact hD (h ▸ dvd_zero _)

private def family1 : Point ℤ[X] := fun i => poly (SeedCoefficients.family1 i)

set_option maxHeartbeats 2000000 in
private theorem access1 {n s : ℤ} (hs : ¬3 ∣ s) (hc : n*s^3 ≡ 1 [ZMOD 27]) :
    OnPath n 3 (lifted family1 n s) := by
  obtain ⟨t,ht⟩ := hc.symm.dvd
  have hv : n*s^3 = 1+27*t := by omega
  apply with_seed (A:=family1) (e:=85184) (j:=2187) (by decide) (by decide) hs
  · intro v
    simp [On,atParam,family1,SeedCoefficients.family1,poly,List.foldl]
    ring
  · refine ⟨?_,?_,?_⟩ <;> simp [family1,SeedCoefficients.family1,poly,List.foldl]
  · intro i
    rw [hv]
    fin_cases i <;> simp [family1,SeedCoefficients.family1,poly,List.foldl] <;> ring_nf <;> omega
  · rw [hv]
    simp [family1,SeedCoefficients.family1,poly,List.foldl]
    ring_nf
    omega

private def family2 : Point ℤ[X] := fun i => poly (SeedCoefficients.family2 i)

set_option maxHeartbeats 2000000 in
private theorem access2 {n s : ℤ} (hs : ¬3 ∣ s) (hc : n*s^3 ≡ 2 [ZMOD 9]) :
    OnPath n 3 (lifted family2 n s) := by
  obtain ⟨t,ht⟩ := hc.symm.dvd
  have hv : n*s^3 = 2+9*t := by omega
  apply with_seed (A:=family2) (e:=1331) (j:=6561) (by decide) (by decide) hs
  · intro v
    simp [On,atParam,family2,SeedCoefficients.family2,poly,List.foldl]
    ring
  · refine ⟨?_,?_,?_⟩ <;> simp [family2,SeedCoefficients.family2,poly,List.foldl]
  · intro i
    rw [hv]
    fin_cases i <;> simp [family2,SeedCoefficients.family2,poly,List.foldl] <;> ring_nf <;> omega
  · rw [hv]
    simp [family2,SeedCoefficients.family2,poly,List.foldl]
    ring_nf
    omega

private def family3 : Point ℤ[X] := fun i => poly (SeedCoefficients.family3 i)

set_option maxHeartbeats 2000000 in
private theorem access3 {n s : ℤ} (hs : ¬3 ∣ s) (hc : n*s^3 ≡ 3 [ZMOD 243]) :
    OnPath n 3 (lifted family3 n s) := by
  obtain ⟨t,ht⟩ := hc.symm.dvd
  have hv : n*s^3 = 3+243*t := by omega
  apply with_seed (A:=family3) (e:=29869291330280591026706963296680648019968) (j:=22876792454961) (by decide) (by decide) hs
  · intro v
    simp [On,atParam,family3,SeedCoefficients.family3,poly,List.foldl]
    ring
  · refine ⟨?_,?_,?_⟩ <;> simp [family3,SeedCoefficients.family3,poly,List.foldl]
  · intro i
    rw [hv]
    fin_cases i <;> simp [family3,SeedCoefficients.family3,poly,List.foldl] <;> ring_nf <;> omega
  · rw [hv]
    simp [family3,SeedCoefficients.family3,poly,List.foldl]
    ring_nf
    omega

private def family6 : Point ℤ[X] := fun i => poly (SeedCoefficients.family6 i)

set_option maxHeartbeats 2000000 in
private theorem access6 {n s : ℤ} (hs : ¬3 ∣ s) (hc : n*s^3 ≡ 6 [ZMOD 81]) :
    OnPath n 3 (lifted family6 n s) := by
  obtain ⟨t,ht⟩ := hc.symm.dvd
  have hv : n*s^3 = 6+81*t := by omega
  apply with_seed (A:=family6) (e:=-18075490334784) (j:=68630377364883) (by decide) (by decide) hs
  · intro v
    simp [On,atParam,family6,SeedCoefficients.family6,poly,List.foldl]
    ring
  · refine ⟨?_,?_,?_⟩ <;> simp [family6,SeedCoefficients.family6,poly,List.foldl]
  · intro i
    rw [hv]
    fin_cases i <;> simp [family6,SeedCoefficients.family6,poly,List.foldl] <;> ring_nf <;> omega
  · rw [hv]
    simp [family6,SeedCoefficients.family6,poly,List.foldl]
    ring_nf
    omega

private def family12 : Point ℤ[X] := fun i => poly (SeedCoefficients.family12 i)

set_option maxHeartbeats 2000000 in
private theorem access12 {n s : ℤ} (hs : ¬3 ∣ s) (hc : n*s^3 ≡ 12 [ZMOD 81]) :
    OnPath n 3 (lifted family12 n s) := by
  obtain ⟨t,ht⟩ := hc.symm.dvd
  have hv : n*s^3 = 12+81*t := by omega
  apply with_seed (A:=family12) (e:=248272703488870629829428477789655655251968) (j:=847288609443) (by decide) (by decide) hs
  · intro v
    simp [On,atParam,family12,SeedCoefficients.family12,poly,List.foldl]
    ring
  · refine ⟨?_,?_,?_⟩ <;> simp [family12,SeedCoefficients.family12,poly,List.foldl]
  · intro i
    rw [hv]
    fin_cases i <;> simp [family12,SeedCoefficients.family12,poly,List.foldl] <;> ring_nf <;> omega
  · rw [hv]
    simp [family12,SeedCoefficients.family12,poly,List.foldl]
    ring_nf
    omega

/-- Select a specific lifted seed whose endpoint is integral at three. -/
theorem seed_path (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (h9 : n%9≠0) :
    ∃ (j : Fin 5) (s : ℤ), s≠0 ∧ OnPath n 3
      (lifted (fun i => poly (SeedCoefficients.rows j i)) n s) := by
  obtain ⟨s,hs,h⟩ := IntegralAtThree.choose_seed n hn h9
  have hsn : s≠0 := fun e => hs (e ▸ dvd_zero _)
  rcases h with h|h|h|h|h
  · exact ⟨0,s,hsn,access1 hs h⟩
  · exact ⟨1,s,hsn,access2 hs h⟩
  · exact ⟨2,s,hsn,access3 hs h⟩
  · exact ⟨3,s,hsn,access6 hs h⟩
  · exact ⟨4,s,hsn,access12 hs h⟩

def richCurve (k s d : ℤ) : Point ℤ[X] :=
  let K := C k*X^3
  let H := C (s^6)-K*C (s^3)+K^2
  ![(C (s^3)+K)*H,3*K*C (s^6)-C (s^9)-K^3,
    3*K*C (s^3)*(C (s^3)-K),C d*X*C (s^2)*H]

abbrev richmondPath (n s : ℤ) := richCurve (3*n) s 3

theorem richmond_path (n : ℤ) (m : ℕ) (hm : 0 < m) (h3 : IsCoprime 3 (m : ℤ)) :
    ∃ s : ℤ, s≠0 ∧ OnPath n m (richmondPath n s) := by
  obtain ⟨s,hspos,hcop⟩ := DenominatorAvoidance.choose_parameter (3*n) m hm
  have hs : s≠0 := by rintro rfl; simp at hspos
  let F := richmondPath n s
  refine ⟨s,hs,atParam F 1,s^9,1,pow_ne_zero _ hs,one_ne_zero,?_,?_,?_,?_,?_⟩
  · intro t
    simp [On,atParam,richmondPath,richCurve]
    ring
  · funext i
    fin_cases i <;> simp [atParam,richmondPath,richCurve,infinity]
    ring
  · funext i; simp [F,scale]
  · change IsCoprime (m:ℤ) ((F 3).eval 1)
    convert h3.symm.mul_right hcop using 1
    simp [F,richCurve,DenominatorAvoidance.normFactor]
    ring
  · change (F 3).eval 1 ≠ 0
    have he : (F 3).eval 1 = 3*(s^2*DenominatorAvoidance.normFactor (3*n) s) := by
      simp [F,richCurve,DenominatorAvoidance.normFactor]
      ring
    rw [he]; positivity

theorem richmond_path_nine (k : ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ s : ℤ, s≠0 ∧ OnPath (9*k) m (richCurve k s 1) := by
  obtain ⟨s,hspos,hcop⟩ := DenominatorAvoidance.choose_parameter k m hm
  have hs : s≠0 := by rintro rfl; simp at hspos
  let F := richCurve k s 1
  refine ⟨s,hs,atParam F 1,s^9,1,pow_ne_zero _ hs,one_ne_zero,?_,?_,?_,?_,?_⟩
  · intro t; simp [On,atParam,richCurve]; ring
  · funext i; fin_cases i <;> simp [atParam,richCurve,infinity]; ring
  · funext i; simp [F,scale]
  · simpa [F,atParam,richCurve,DenominatorAvoidance.normFactor] using hcop
  · change (F 3).eval 1≠0
    have he : (F 3).eval 1=s^2*DenominatorAvoidance.normFactor k s := by
      simp [F,richCurve,DenominatorAvoidance.normFactor]
    rw [he]; positivity

/-- An affine endpoint of the second seed for every integer target. -/
theorem seed_path_any (n : ℤ) : OnPath n 1
    (lifted (fun i => poly (SeedCoefficients.rows 1 i)) n 1) := by
  let F := lifted family2 n 1
  change OnPath n 1 F
  refine ⟨atParam F 1,1331,1,by decide,one_ne_zero,?_,?_,?_,isCoprime_one_left,?_⟩
  · intro t
    change On n (atParam (lifted family2 n 1) t)
    rw [eval_lifted]
    simp [On,family2,SeedCoefficients.family2,poly,List.foldl]
    ring
  · funext i; fin_cases i <;> simp [F,lifted,atParam,family2,SeedCoefficients.family2,poly,List.foldl,infinity]
  · funext i; simp [scale]
  · change (atParam (lifted family2 n 1) 1) 3≠0
    rw [eval_lifted]
    simp [family2,SeedCoefficients.family2,poly,List.foldl]
    nlinarith [sq_nonneg (2*n^2-11*n),sq_nonneg (47*n+26)]

private theorem access_away (n : ℤ) (m : ℕ) (hm : 0 < m) (h3 : IsCoprime 3 (m : ℤ)) :
    Accessible n m := by
  obtain ⟨_,_,h⟩ := richmond_path n m hm h3
  exact ⟨_,h⟩

/-- Every admissible n has an exact rational representation by three cubes
with a positive common denominator coprime to any given positive modulus. -/
theorem avoid (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (m : ℕ) (hm : 0 < m) :
    ∃ D : ℤ, 0 < D ∧ IsCoprime (m:ℤ) D ∧ IsSumOfThreeCubes (D^3*n) := by
  by_cases h9 : n%9=0
  · have h := DenominatorAvoidance.avoid (n/9) m hm
    rwa [show 9*(n/9)=n by omega] at h
  obtain ⟨j,s,_,hpath⟩ := seed_path n hn h9
  have hA : Accessible n 3 := ⟨_,hpath⟩
  obtain ⟨k,b,hb,hmb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 3 (by decide)
  have hbpos : 0 < b := by by_contra! hz; simp [show b=0 by omega] at hmb; omega
  have h3b : IsCoprime (3:ℤ) (b:ℤ) :=
    (show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.2 (by exact_mod_cast hb)
  obtain ⟨D,hD,hr⟩ := combine h3b hA (access_away n b hbpos h3b)
  have h3 := hD.of_mul_left_left
  have hnD : D ≠ 0 := by
    have := (show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.1 h3
    rintro rfl; exact this (dvd_zero _)
  have hmD : IsCoprime (m:ℤ) D := by
    rw [hmb]; push_cast
    exact h3.pow_left.mul_left hD.of_mul_left_right
  by_cases hp : 0 < D
  · exact ⟨D,hp,hmD,hr⟩
  · obtain ⟨x,y,z,he⟩ := hr
    refine ⟨-D,by omega,?_, -x,-y,-z,?_⟩
    · obtain ⟨u,v,huv⟩ := hmD
      exact ⟨u,-v,by linear_combination huv⟩
    · linear_combination -he

theorem criterion (n : ℤ) :
    (∀ m : ℕ, 0 < m → ∃ D : ℤ, 0 < D ∧ IsCoprime (m:ℤ) D ∧
      IsSumOfThreeCubes (D^3*n)) ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  refine ⟨fun h => ?_,avoid n⟩
  obtain ⟨D,_,hD,hr⟩ := h 3 (by decide)
  exact (IntegralAtThree.criterion n).1
    ⟨D,(show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.1 hD,hr⟩

private theorem family_nine (k : ℤ) : PolynomialDenominators.AdmissibleFamily (9*k) := by
  let H : ℤ[X] := X^6-C k*X^3+C (k^2)
  let F : Point ℤ[X] := ![(X^3+C k)*H,3*C k*X^6-X^9-C (k^3),
    3*C k*X^3*(X^3-C k),X^2*H]
  refine ⟨F,?_,?_⟩
  · intro t
    simp [On,atParam,F,H]; ring
  · intro p hp
    obtain ⟨s,_,hs⟩ := DenominatorAvoidance.choose_parameter k p hp.pos
    refine ⟨s,?_⟩
    have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
    simpa [F,H,DenominatorAvoidance.normFactor] using pp.coprime_iff_not_dvd.1 hs

/-- A single family of four integer polynomials, depending only on n,
describes exact scaled representations and has no fixed prime divisor in
its denominator polynomial. -/
theorem polynomial_family (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    PolynomialDenominators.AdmissibleFamily n := by
  by_cases hk : ∃ z : ℤ, n=z^3
  · obtain ⟨z,rfl⟩ := hk
    let F : Point ℤ[X] := ![C z,0,0,1]
    refine ⟨F,fun t => ?_,fun p hp => ⟨0,?_⟩⟩
    · simp [On,atParam,F]
    · simp [F]; exact_mod_cast (fun h : p ∣ 1 => hp.ne_one (Nat.dvd_one.mp h))
  by_cases h9 : n%9=0
  · simpa only [show 9*(n/9)=n by omega] using family_nine (n/9)
  obtain ⟨j,s,_,hpath⟩ := seed_path n hn h9
  have hA : Accessible n 3 := ⟨_,hpath⟩
  obtain ⟨A,P,e,a,he,ha,hA,A0,A1,hP,hPd⟩ := hA
  let m := (P 3).natAbs
  have h3m : IsCoprime (3:ℤ) (m:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast]
    exact Int.isCoprime_iff_gcd_eq_one.mp hP
  obtain ⟨B,Q,f,b,hf,hb,hB,B0,B1,hQ,hQd⟩ := access_away n m (Int.natAbs_pos.mpr hPd) h3m
  obtain ⟨F,c,d,hc,hd,hF,h0,h1⟩ := connect_paths A B P Q hk he ha hf hb hA A0 A1 hPd hB B0 B1 hQd
  apply PolynomialDenominators.of_endpoints F (swap Q) (swap P) hF h0 h1 hc hd hQd hPd
  change IsCoprime (Q 3) (P 3)
  apply IsCoprime.symm
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast] at hQ
  exact Int.isCoprime_iff_gcd_eq_one.2 hQ

end FiniteDenominators
end ThreeCubesResearch
