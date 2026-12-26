import Dec26TwistGrid
import PrescribedSplice

/-! Exact content control through the flex at infinity and a 3-adic
endpoint. Only the first numerator must stay coprime to the denominator. -/
namespace ThreeCubesResearch.TwistSeed
open Polynomial FiniteDenominators CubicPath

theorem first_bound (j : Fin 5) (n s : ℤ) (h : (lifted (seed j) n s 0).eval 0 ≠ 0) :
    ∃ R : ℤ, R ≠ 0 ∧ ∀ (p : ℕ), p.Prime → ∀ t : ℤ, (p:ℤ) ∣ (lifted (seed j) n s 0).eval t →
      (p:ℤ) ∣ (lifted (seed j) n s 3).eval t → (p:ℤ) ∣ R := by
  have he0 (t : ℤ) : (lifted (seed j) n s 0).eval t=(seed j 0).eval (n*(s*t)^3) := by
    simp [lifted,eval_comp]
  have he3 (t : ℤ) : (lifted (seed j) n s 3).eval t=(seed j 3).eval (n*(s*t)^3)*(s*t) := by
    simp [lifted,eval_comp]
  rw [he0,mul_zero,zero_pow (by decide : 3≠0),mul_zero] at h
  have hn : seed j 0 ≠ 0 := fun e => h (by rw [e,eval_zero])
  obtain ⟨r,hr,hd⟩ := SpliceSupport.common_bound _ _ hn (separated j)
  refine ⟨r*(seed j 0).eval 0,mul_ne_zero hr h,fun p hp t hz hu => ?_⟩
  rw [he0] at hz
  rw [he3] at hu
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hu with hv|hv
  · exact dvd_mul_of_dvd_left (hd _ _ hz hv) _
  have hb : (p:ℤ) ∣ n*(s*t)^3-0 := by
    rw [sub_zero]
    exact dvd_mul_of_dvd_right (dvd_pow hv (by decide : 3 ≠ 0)) _
  exact dvd_mul_of_dvd_right ((dvd_sub_right hz).mp
    (hb.trans (sub_dvd_eval_sub _ _ (seed j 0)))) _

private theorem scaled_coprime {x a b m : ℤ} (hx : b*x ≡ a [ZMOD m])
    (hm : IsCoprime m a) : IsCoprime m x := by
  obtain ⟨v,hv⟩ := hx.dvd
  obtain ⟨s,t,ht⟩ := hm
  exact ⟨s+t*v,t*b,by linear_combination ht - t*hv⟩

def Good (P : Point ℤ) : Prop := ¬3 ∣ P 1 ∧ 3 ∣ P 1-P 2

theorem via_pair {n m : ℤ} {F : Point ℤ[X]} (P : Point ℤ) (e a : ℤ)
    (he : e ≠ 0) (ha : a ≠ 0)
    (hF : ∀ t, On n (atParam F t)) (h0 : atParam F 0 = infinity e)
    (h1 : atParam F 1 = scale a P) (hP : IsCoprime 3 (P 3)) (hm : IsCoprime 3 m)
    (bad : (F 0).eval 0 ≠ 0 → ∃ R : ℤ, R ≠ 0 ∧ ∀ (p : ℕ), p.Prime → ∀ t : ℤ,
      (p:ℤ) ∣ (F 0).eval t → (p:ℤ) ∣ (F 3).eval t → (p:ℤ) ∣ R) :
    ∃ Q : Point ℤ, On n Q ∧ IsCoprime 3 (Q 3) ∧ IsCoprime (Q 0) (Q 3) ∧
      IsCoprime m (Q 1) ∧ m ∣ Q 2 ∧ m ∣ Q 3 ∧ m ∣ Q 0+Q 1 ∧
      (Good P → Good Q) := by
  obtain ⟨R,hR,hbad⟩ := bad (by rw [show (F 0).eval 0=e from congrFun h0 0]; exact he)
  obtain ⟨i,u,h3u,hu⟩ := split_three he
  obtain ⟨j,v,h3v,hv⟩ := split_three ha
  obtain ⟨k,r,h3r,hr⟩ := split_three hR
  let M := m*r
  let b : ℤ := 3^j
  have cp : Prime (3:ℤ) := by norm_num
  have cm := hm.mul_right (cp.coprime_iff_not_dvd.mpr h3r)
  have h3 : IsCoprime 3 (u*M) := (cp.coprime_iff_not_dvd.mpr h3u).mul_right cm
  have hc : IsCoprime (u*M) (b*3) := (h3.symm.pow_right).mul_right h3.symm
  have un : u≠0 := fun ez => h3u (ez ▸ dvd_zero _)
  have bn : b≠0 := pow_ne_zero _ (by decide)
  have e0 (l : Fin 4) : (F l).eval 0=u*infinity (3^i) l := by
    rw [show (F l).eval 0=infinity e l from congrFun h0 l,hu]
    fin_cases l <;> simp [infinity] <;> ring
  have e1 (l : Fin 4) : (F l).eval 1=b*scale v P l := by
    rw [show (F l).eval 1=a*P l from congrFun h1 l,hv]
    simp [b,scale,mul_assoc]
  obtain ⟨t,hs⟩ := PrescribedSplice.two_endpoints F _ _ u b M 3 un bn hc e0 e1
  obtain ⟨Q,hQ,hx,hy⟩ := hs 0
  simp only [zero_mul,add_zero] at hQ
  have cd := scaled_coprime (hy 3) ((cp.coprime_iff_not_dvd.mpr h3v).mul_right hP)
  have c0 : IsCoprime M (Q 0) := scaled_coprime (hx 0) cm.symm.pow_right
  have c1 : IsCoprime M (Q 1) := scaled_coprime (hx 1) (cm.symm.pow_right.neg_right)
  have dv (x : ℤ) (hh : b*x ≡ 0 [ZMOD M]) : m ∣ x :=
    (hm.symm.pow_right (n:=j)).dvd_of_dvd_mul_left
      ((hh.of_dvd (dvd_mul_right m r)).dvd_iff.mpr (dvd_zero _))
  refine ⟨Q,?_,cd,?_,c1.of_mul_left_left,dv _ (hx 2),dv _ (hx 3),dv _ ?_,?_⟩
  · have hh := hF t
    simp only [On,atParam,hQ] at hh
    unfold On
    apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero un bn))
    linear_combination hh
  · rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
    apply Nat.coprime_of_dvd
    intro p hp x y
    have hx0 : (p:ℤ) ∣ Q 0 := Int.natCast_dvd.mpr x
    have hy3 : (p:ℤ) ∣ Q 3 := Int.natCast_dvd.mpr y
    have pr := Nat.prime_iff_prime_int.mp hp
    have d := hbad p hp t (by rw [hQ]; exact dvd_mul_of_dvd_right hx0 _)
      (by rw [hQ]; exact dvd_mul_of_dvd_right hy3 _)
    rw [hr] at d
    rcases pr.dvd_mul.mp d with h|h
    · exact pr.not_isUnit (cd.isUnit_of_dvd' (pr.dvd_of_dvd_pow h) hy3)
    · exact pr.not_isUnit (c0.isUnit_of_dvd' (dvd_mul_of_dvd_right h m) hx0)
  · rw [mul_add]
    simpa [infinity] using (hx 0).add (hx 1)

  · rintro ⟨h1,h12⟩
    constructor
    · exact cp.coprime_iff_not_dvd.mp (scaled_coprime (hy 1)
        ((cp.coprime_iff_not_dvd.mpr h3v).mul_right (cp.coprime_iff_not_dvd.mpr h1)))
    · have hs := (hy 1).sub (hy 2)
      simp only [scale,←mul_sub] at hs
      exact (cp.coprime_iff_not_dvd.mpr h3u).dvd_of_dvd_mul_left
        (hs.dvd_iff.mpr (dvd_mul_of_dvd_right h12 _))

theorem flex {n m : ℤ} {F : Point ℤ[X]} (hf : OnPath n 3 F) (hm : IsCoprime 3 m)
    (bad : (F 0).eval 0 ≠ 0 → ∃ R : ℤ, R ≠ 0 ∧ ∀ (p : ℕ), p.Prime → ∀ t : ℤ,
      (p:ℤ) ∣ (F 0).eval t → (p:ℤ) ∣ (F 3).eval t → (p:ℤ) ∣ R) :
    ∃ Q : Point ℤ, On n Q ∧ IsCoprime 3 (Q 3) ∧ IsCoprime (Q 0) (Q 3) ∧
      IsCoprime m (Q 1) ∧ m ∣ Q 2 ∧ m ∣ Q 3 ∧ m ∣ Q 0+Q 1 := by
  obtain ⟨P,e,a,he,ha,hF,h0,h1,hP,_⟩ := hf
  obtain ⟨Q,eq,hd,hc,hx,dy,dd,ds,_⟩ := via_pair P e a he ha hF h0 h1 hP hm bad
  exact ⟨Q,eq,hd,hc,hx,dy,dd,ds⟩

#print axioms via_pair
#print axioms flex
end ThreeCubesResearch.TwistSeed
