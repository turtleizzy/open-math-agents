import Dec26DyadicDenominator
import InertResidualDescent

/-! Prime Fermat residuals. On a primitive pair of least denominator, the prime lies
in the Eisenstein norm factor. The argument includes the case of a pole at three. -/

namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors InertResidualDescent EisensteinCube DyadicNorm

def Least (k t : ℤ) : Prop :=
  t ≠ 0 ∧ ∀ x y d : ℤ, d ≠ 0 → x^3+y^3=k*d^3 → t.natAbs ≤ d.natAbs

theorem concentrates_prime {p : ℤ} (hp : Prime p) : Concentrates p := by
  intro L M P t _ _ _ _ h
  have d : p∣L*M*P := ⟨t^3,h⟩
  simpa only [hp.dvd_mul, or_assoc] using d

private theorem shrink {k L M P t : ℤ} (hk : k ≠ 0) (ht : t ≠ 0)
    (lm : IsCoprime L M) (lp : IsCoprime L P) (mp : IsCoprime M P)
    (hs : L+M=P) (hd : k ∣ P) (he : L*M*P=k*t^3) :
    ∃ x y d : ℤ, d ≠ 0 ∧ x^3+y^3=k*d^3 ∧ d.natAbs ≤ t.natAbs := by
  obtain ⟨x,y,d,hx,hy,hp,eq⟩ := three_factors hk lm lp mp hd he
  have dn : d ≠ 0 := by intro h; rw [eq,h,mul_zero] at ht; exact ht rfl
  have nz : x*y ≠ 0 := by intro h; rw [eq,h,zero_mul] at ht; exact ht rfl
  refine ⟨x,y,d,dn,by rw [←hx,←hy,hs,hp],?_⟩
  rw [eq,Int.natAbs_mul]
  simpa using Nat.mul_le_mul_right d.natAbs (Int.natAbs_pos.mpr nz)

theorem shrink_sum {k L M P t : ℤ} (hk : k ≠ 0) (ht : t ≠ 0)
    (conc : Concentrates k) (lm : IsCoprime L M)
    (hs : L+M=P) (he : L*M*P=k*t^3) :
    ∃ x y d : ℤ, d ≠ 0 ∧ x^3+y^3=k*d^3 ∧ d.natAbs ≤ t.natAbs := by
  have lp : IsCoprime L P := by
    obtain ⟨u,v,h⟩ := lm
    exact ⟨u-v,v,by rw [←hs];linear_combination h⟩
  have mp : IsCoprime M P := by
    obtain ⟨u,v,h⟩ := lm
    exact ⟨v-u,u,by rw [←hs];linear_combination h⟩
  rcases conc L M P t lm lp mp hs he with h|h|h
  · simpa using shrink hk (neg_ne_zero.mpr ht) mp.symm.neg_right lp.symm lm.symm.neg_left
      (show P+-M=L by omega) h (show P*(-M)*L=k*(-t)^3 by linear_combination -he)
  · simpa using shrink hk (neg_ne_zero.mpr ht) lp.symm.neg_right mp.symm lm.neg_left
      (show P+-L=M by omega) h (show P*(-L)*M=k*(-t)^3 by linear_combination -he)
  · exact shrink hk ht lm lp mp hs h he

theorem normal_norm {k a b t : ℤ} (hk : 2<k) (hd : TwoClass k)
    (conc : Concentrates k) (hab : IsCoprime a b) (ht : Least k t)
    (he : a^3+b^3=k*t^3) (hs : ¬3∣a+b) :
    ¬IsCoprime k (Q a b) := by
  have hd3 : ¬3∣k := by unfold TwoClass at hd;omega
  have hm := normal_mod hd hs he
  have ht3 : ¬3∣t := by
    intro h
    have dv : (3:ℤ)∣(a+b)^3 :=
      ⟨k*(t/3)*t^2+a*b*(a+b),by
        have he' : t=3*(t/3) := by omega
        linear_combination he + k*t^2*he'⟩
    exact hs (Int.prime_three.dvd_of_dvd_pow dv)
  intro h
  obtain ⟨x,y,d,_,_,_,dn,eq,lt⟩ :=
    smaller_of_concentration hk hd3 h conc hab (by omega) (by omega) ht3 he
  exact lt.not_ge (ht.2 x y d (fun h => dn (h ▸ dvd_zero _)) eq)

/-- Removing the factor of three leaves two coprime factors and a smaller scale. -/
theorem over_three {k a b t : ℤ} (hk : ¬3∣k) (hab : IsCoprime a b)
    (he : a^3+b^3=k*t^3) (hs : 3∣a+b) :
    ∃ s u v : ℤ, t=3*u ∧ a+b=3*s ∧ s=3*v ∧ IsCoprime (a-s) s ∧
      ¬3∣Q (a-s) s ∧ IsCoprime (Q (a-s) s) v ∧ Q (a-s) s*v=k*u^3 := by
  obtain ⟨s,hs⟩ := hs
  have cs : IsCoprime a s := by
    obtain ⟨x,y,h⟩ := hab
    exact ⟨x-y,3*y,by linear_combination h-y*hs⟩
  have na : ¬3∣a := by
    intro h
    exact Int.prime_three.not_isUnit (hab.isUnit_of_dvd' h (by omega))
  have cm : IsCoprime (a-s) s := by
    obtain ⟨x,y,h⟩ := cs
    exact ⟨x,x+y,by linear_combination h⟩
  have hn : ¬3∣Q (a-s) s := by
    intro h
    have w : (3:ℤ)∣a^2 := by
      rw [show a^2=Q (a-s) s+3*(a*s-s^2) by unfold Q;ring]
      exact dvd_add h (dvd_mul_right _ _)
    exact na (Int.prime_three.dvd_of_dvd_pow w)
  have cp : IsCoprime (Q (a-s) s) s := by
    obtain ⟨x,y,h⟩ := cs.pow_left (m:=2)
    exact ⟨x,y+3*x*(a-s),by unfold Q;linear_combination h⟩
  have eq : Q (a-s) s*(9*s)=k*t^3 := by
    rw [show b=3*s-a by omega] at he
    unfold Q
    linear_combination he
  have dt : 3∣t := by
    have dv : (3:ℤ)∣k*t^3 := by rw [←eq];exact dvd_mul_of_dvd_right (by omega) _
    exact Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd dv).resolve_left hk)
  obtain ⟨u,hu⟩ := dt
  have es : Q (a-s) s*s=3*(k*u^3) := by
    rw [hu] at eq
    linarith only [eq]
  obtain ⟨v,hv⟩ := (Int.prime_three.dvd_or_dvd
    (show (3:ℤ)∣Q (a-s) s*s from ⟨_,es⟩)).resolve_left hn
  refine ⟨s,u,v,hu,hs,hv,cm,hn,
    cp.of_isCoprime_of_dvd_right ⟨3,by rw [hv,mul_comm]⟩,?_⟩
  apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
  linear_combination es - Q (a-s) s*hv

theorem over_three_norm {k a t s u v : ℤ} (hk : k≠0) (conc : Concentrates k)
    (ht : Least k t) (hu : t=3*u) (hv : s=3*v)
    (cs : IsCoprime (a-s) s) (hn : ¬3∣Q (a-s) s)
    (cp : IsCoprime (Q (a-s) s) v) (he : Q (a-s) s*v=k*u^3) :
    ¬IsCoprime k (Q (a-s) s) := by
  intro h
  have div : k∣v := h.dvd_of_dvd_mul_left ⟨u^3,he⟩
  obtain ⟨w,d,f,hw,_,hv',hu'⟩ :=
    three_factors hk (isCoprime_one_right) cp (isCoprime_one_left) div
      (show Q (a-s) s*1*v=k*u^3 by simpa using he)
  have un : u≠0 := fun h => ht.1 (by rw [hu,h,mul_zero])
  have fn : f≠0 := by intro h;rw [hu',h,mul_zero] at un;exact un rfl
  have nn : w*d ≠ 0 := by intro h;rw [hu',h,zero_mul] at un;exact un rfl
  have lt : f.natAbs < t.natAbs := by
    have H : f.natAbs ≤ u.natAbs := by
      rw [hu',Int.natAbs_mul]
      simpa using Nat.mul_le_mul_right f.natAbs (Int.natAbs_pos.mpr nn)
    rw [hu,Int.natAbs_mul]
    have := Int.natAbs_pos.mpr un
    norm_num
    omega
  have ca : IsCoprime (a-2*s) (a-s) := by
    obtain ⟨i,j,h⟩ := cs
    exact ⟨-j,i+j,by linear_combination h⟩
  have e : Q (a-2*s) (a-s)=Q (a-s) s := by unfold Q;ring
  have ne : ¬3∣a-2*s := by
    intro h
    apply hn
    exact dvd_add (dvd_sub (dvd_pow (by omega) (by decide : 2≠0))
      (dvd_mul_of_dvd_right (by omega) _)) (dvd_pow (by omega) (by decide : 2≠0))
  obtain ⟨r,l,ha,hb⟩ := parametrized ca
    (Int.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣Q (a-2*s) (a-s) by rw [e];exact hn))
    (show (a-2*s)%3=(a-s)%3 by omega) ne (e.trans hw)
  have si : s=imagCube r l := by omega
  have rl : IsCoprime r l := by
    obtain ⟨i,j,h⟩ := ca
    rw [ha,hb] at h
    exact ⟨i*(r^2-3*r*l)+j*(r^2-3*l^2),(i+j)*l^2,by
      unfold realCube imagCube at h;linear_combination h⟩
  have cl : IsCoprime l (r-l) := by
    obtain ⟨i,j,h⟩ := rl
    exact ⟨i+j,i,by linear_combination h⟩
  have eq : l*(r-l)*r=k*f^3 := by
    unfold imagCube at si
    linarith only [hv,hv',si]
  obtain ⟨x,y,m,mn,em,le⟩ := shrink_sum hk fn conc cl (show l+(r-l)=r by omega) eq
  exact (le.trans_lt lt).not_ge (ht.2 x y m mn em)

end ThreeCubesResearch.PrimeImage
