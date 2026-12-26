import Dec26DyadicFactors

/-! Primitive numerator pairs. Division by the ramified factor of norm three
requires a separate congruence when the denominator is divisible by three. -/

namespace ThreeCubesResearch.DyadicNorm
open InertResidualFactors

def TwoClass (D : ℤ) : Prop := D%9=2 ∨ D%9=7
deriving Decidable

theorem cubic (a : ℤ) :
    (a%3=0 ∧ a^3%9=0) ∨ (a%3=1 ∧ a^3%9=1) ∨ (a%3=2 ∧ a^3%9=8) := by
  have he : a=a%3+3*(a/3) := by omega
  have hh : a^3 ≡ (a%3)^3 [ZMOD 9] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((a%3)^2*(a/3)+3*(a%3)*(a/3)^2+3*(a/3)^3),?_⟩
    linear_combination -(a^2+a*(a%3+3*(a/3))+(a%3+3*(a/3))^2)*he
  change a^3%9 = (a%3)^3%9 at hh
  rw [hh]
  have hr : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  rcases hr with h|h|h <;> rw [h] <;> decide

theorem normal_mod {a b D t : ℤ} (hd : TwoClass D) (hs : ¬3∣a+b)
    (eq : a^3+b^3=D*t^3) : 3 ∣ a-b := by
  have h := congrArg (fun n:ℤ => n%9) eq
  change (a^3+b^3)%9=(D*t^3)%9 at h
  rw [Int.add_emod,Int.mul_emod] at h
  have ha := cubic a
  have hb := cubic b
  unfold TwoClass at hd
  rcases cubic t with h0|h0|h0 <;> rcases hd with h1|h1 <;>
    rw [h1,h0.2] at h <;> norm_num at h <;> omega

theorem normal {a b D t : ℤ} (good : Supported D) (hd : TwoClass D)
    (hab : IsCoprime a b) (hs : ¬3∣a+b)
    (eq : a^3+b^3=D*t^3) : 2 ∣ a+b := by
  have nz : D ≠ 0 := by unfold TwoClass at hd; omega
  have hc : IsCoprime (-b) (a-b) := by
    obtain ⟨u,v,hu⟩ := hab
    exact ⟨-u-v,u,by linear_combination hu⟩
  have hq : Q (-b) (a-b) = Q a b := by unfold Q;ring
  have ht : ¬3∣Q (-b) (a-b) := by
    rw [hq]
    intro h
    have e : (3:ℤ)∣(a+b)^2 :=
      (show (a+b)^2=Q a b+3*(a*b) by unfold Q;ring).symm ▸
        (dvd_add h (dvd_mul_right 3 (a*b)))
    exact hs (Int.prime_three.dvd_of_dvd_pow e)
  have cp : IsCoprime (Q (-b) (a-b)) (a+b) := by rw [hq];exact (sum_coprime hab hs).symm
  have hp : Q (-b) (a-b)*(a+b)=D*t^3 := by rw [hq]; unfold Q;linear_combination eq
  have hz := coord nz good hc ht (normal_mod hd hs eq) cp hp
  omega

theorem ramified {a b D t : ℤ} (good : Supported D) (hd : TwoClass D)
    (hab : IsCoprime a b) (hs : 3∣a+b)
    (eq : a^3+b^3=D*t^3) : 2 ∣ a+b := by
  have nz : D ≠ 0 := by unfold TwoClass at hd; omega
  have hn : ¬3∣D := by unfold TwoClass at hd; omega
  obtain ⟨s,hs⟩ := hs
  have hb : b=3*s-a := by omega
  have ca : IsCoprime a s := by
    obtain ⟨u,v,hu⟩ := hab
    rw [hb] at hu
    exact ⟨u-v,3*v,by linear_combination hu⟩
  have ua : ¬3∣a := by
    intro h
    have h1 : (3:ℤ)∣1 := by
      obtain ⟨u,v,hu⟩ := hab
      rw [←hu]
      exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right (show (3:ℤ)∣b by omega) _)
    omega
  have cp : IsCoprime (a-s) s := by
    obtain ⟨u,v,hu⟩ := ca
    exact ⟨u,u+v,by linear_combination hu⟩
  have ht : ¬3∣Q (a-s) s := by
    intro h
    have h' : (3:ℤ)∣a^2 := by
      rw [show a^2 = Q (a-s) s+3*(a*s-s^2) by unfold Q;ring]
      exact dvd_add h (dvd_mul_right _ _)
    exact ua (Int.prime_three.dvd_of_dvd_pow h')
  have cp' : IsCoprime (Q (a-s) s) s := by
    obtain ⟨u,v,hu⟩ := ca.pow_left (m:=2)
    exact ⟨u,v+3*u*(a-s),by unfold Q;linear_combination hu⟩
  have cop : IsCoprime (Q (a-s) s) (9*s) := by
    have h3 := (Int.prime_three.coprime_iff_not_dvd.mpr ht).symm
    exact (h3.pow_right (n:=2)).mul_right cp'
  have he : Q (a-s) s*(9*s)=D*t^3 := by
    rw [hb] at eq
    unfold Q
    linear_combination eq
  have dt : 3∣t := by
    have h : (3:ℤ)∣D*t^3 := by rw [←he];exact dvd_mul_of_dvd_right (by omega) _
    exact Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd h).resolve_left hn)
  obtain ⟨u,hu⟩ := dt
  have es : Q (a-s) s*s=3*(D*u^3) := by
    apply mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0)
    rw [hu] at he
    linear_combination he
  have st : (3:ℤ)∣s := (Int.prime_three.dvd_or_dvd
    (show (3:ℤ)∣Q (a-s) s*s from ⟨_,es⟩)).resolve_left ht
  have hz := coord nz good cp ht st cop he
  omega

theorem primitive {a b D t : ℤ} (good : Supported D) (hd : TwoClass D)
    (hab : IsCoprime a b) (eq : a^3+b^3=D*t^3) : 2 ∣ a+b := by
  by_cases hs : 3 ∣ a+b
  · exact ramified good hd hab hs eq
  · exact normal good hd hab hs eq

end ThreeCubesResearch.DyadicNorm
