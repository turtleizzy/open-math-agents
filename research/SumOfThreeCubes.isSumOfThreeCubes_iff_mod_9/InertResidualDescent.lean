import InertResidualFactors

/-! Infinite descent on the denominator of a two-cube representation whose
three coordinates are units at 3. -/

namespace ThreeCubesResearch.InertResidualDescent
open InertResidualFactors EisensteinCube

private theorem factor_coprime {r s a b : ℤ} (hab : IsCoprime a b)
    (ha : a=realCube r s-imagCube r s) (hb : b=realCube r s)
    (h3 : ¬3∣a+b) : IsCoprime (r+s) (r-2*s) := by
  obtain ⟨i,j,ij⟩ := hab
  have eq : a+b=(r+s)*(r-2*s)*(2*r-s) := by rw [ha,hb,sum_factors]
  have cop3 : IsCoprime (3:ℤ) (r+s) := by
    apply Int.prime_three.coprime_iff_not_dvd.2
    intro h
    exact h3 (eq ▸ (dvd_trans h (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))
  obtain ⟨v,n,vn⟩ := cop3
  let k := i*(r^2-3*r*s)+j*(r^2-3*s^2)
  let l := (i+j)*s^2
  have kl : k*r+l*s=1 := by
    rw [ha,hb] at ij; dsimp [k,l,realCube,imagCube] at *; linear_combination ij
  have rel : (2*k+l)*(r+s)+(k-l)*(r-2*s)=3 := by linear_combination 3*kl
  refine ⟨v*(2*k+l)+n,v*(k-l),?_⟩
  linear_combination v*rel+vn

private theorem descend_factors {A B C k t : ℤ} (kn : k≠0) (un : ¬3∣t)
    (ab : IsCoprime A B) (ac : IsCoprime A C) (bc : IsCoprime B C)
    (s : A+B=C) (dc : k∣C) (prod : A*B*C=k*t^3) :
    ∃ x y h : ℤ, IsCoprime x y ∧ ¬3∣x ∧ ¬3∣y ∧ ¬3∣h ∧
      x^3+y^3=k*h^3 ∧ h.natAbs≤t.natAbs := by
  obtain ⟨x,y,h,hx,hy,hc,ht⟩ := three_factors kn ab ac bc dc prod
  have cop := ab.of_isCoprime_of_dvd_left (show x∣A from ⟨x^2,by rw [hx];ring⟩)
  have cop' := cop.of_isCoprime_of_dvd_right (show y∣B from ⟨y^2,by rw [hy];ring⟩)
  rw [ht] at un
  simp only [Int.prime_three.dvd_mul,not_or] at un
  have nz : x*y≠0 := mul_ne_zero (fun h => un.1.1 (h ▸ dvd_zero _)) (fun h => un.1.2 (h ▸ dvd_zero _))
  have scale : h.natAbs≤t.natAbs := by
    rw [ht,Int.natAbs_mul]
    simpa using Nat.mul_le_mul_right h.natAbs (Int.natAbs_pos.mpr nz)
  exact ⟨x,y,h,cop',un.1.1,un.1.2,un.2,by rw [←hx,←hy,s,hc],scale⟩

theorem three_units {m a b u : ℤ} (am : ¬3∣a) (bm : ¬3∣b) (um : ¬3∣u)
    (mm : ¬3∣m) (e : a^3+b^3=m*u^3) :
    a≡b [ZMOD 3] ∧ ¬3∣a+b ∧ IsCoprime 3 (Q a b) := by
  have ea : (a:ZMod 3)≠0 := fun h => am ((ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h)
  have eb : (b:ZMod 3)≠0 := fun h => bm ((ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp h)
  have eu : (u:ZMod 3)≠0 := fun h => um ((ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp h)
  have em : (m:ZMod 3)≠0 := fun h => mm ((ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mp h)
  have eq : (a:ZMod 3)^3+b^3=m*u^3 := by exact_mod_cast congrArg (fun t : ℤ => (t:ZMod 3)) e
  have tbl : ∀ a b : ZMod 3, a≠0 → b≠0 → a^3+b^3≠0 →
      a=b ∧ a+b≠0 ∧ a^2-a*b+b^2≠0 := by decide +kernel
  obtain ⟨eqab,ns,nq⟩ := tbl _ _ ea eb (eq ▸ mul_ne_zero em (pow_ne_zero 3 eu))
  refine ⟨(ZMod.intCast_eq_intCast_iff a b 3).mp eqab,?_,Int.prime_three.coprime_iff_not_dvd.2 ?_⟩
  · intro dv; apply ns; exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr dv
  · intro dv; apply nq; simpa [Q] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr dv

/-- Exactly one of the three coprime factors must absorb the full coefficient
when it is a single prime power. Other coefficients can satisfy the same
condition through a cubic nonresidue at one of their prime divisors. -/
def Concentrates (k : ℤ) : Prop := ∀ L M P t : ℤ,
  IsCoprime L M → IsCoprime L P → IsCoprime M P → L+M=P → L*M*P=k*t^3 →
  k∣L ∨ k∣M ∨ k∣P

theorem smaller_of_concentration {k a b u : ℤ} (big : 2<k)
    (km : ¬3∣k) (mq : IsCoprime k (Q a b)) (concentrate : Concentrates k)
    (cop : IsCoprime a b) (am : ¬3∣a) (bm : ¬3∣b) (um : ¬3∣u) (eq : a^3+b^3=k*u^3) :
    ∃ x y h : ℤ, IsCoprime x y ∧ ¬3∣x ∧ ¬3∣y ∧ ¬3∣h ∧
      x^3+y^3=k*h^3 ∧ h.natAbs<u.natAbs := by
  have kn : k≠0 := by omega
  obtain ⟨ab3,sum3,norm3⟩ := three_units am bm um km eq
  obtain ⟨t,w,sum,norm,scale⟩ := split_coprime_coefficient kn mq cop sum3 eq
  have ta : ¬3∣t := fun h => um (scale ▸ dvd_mul_of_dvd_left h w)
  have bound : t.natAbs<u.natAbs := by
    have wp : 1<w := by
      have nn : 0≤Q a b := EisensteinResidual.norm_nonneg (⟨a,b⟩ : EisensteinResidual.Eis) |>.trans_eq (EisensteinResidual.norm_formula _)
      by_contra! bad
      have wz : 0≤w := by by_contra! neg; nlinarith [mul_neg_of_neg_of_pos neg (sq_pos_of_ne_zero neg.ne)]
      have w1 : w=0 ∨ w=1 := by omega
      have q1 : Q a b≤1 := by rcases w1 with h|h <;> rw [norm,h] <;> decide
      have small : (a+b)^2≤4 := by unfold Q at q1; nlinarith [sq_nonneg (a-b)]
      have plus : -2≤a+b ∧ a+b≤2 := by
        constructor <;> by_contra! h
        · nlinarith [Int.mul_self_le_mul_self (by decide : 0≤(3:ℤ)) (show 3≤ -(a+b) by omega)]
        · nlinarith [Int.mul_self_le_mul_self (by decide : 0≤(3:ℤ)) (show 3≤a+b by omega)]
      have div : k∣a+b := ⟨t^3,sum⟩
      have nz : a+b≠0 := fun h => sum3 (h ▸ dvd_zero _)
      have H := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natAbs_dvd_natAbs.mpr div)
      have : (k.natAbs:ℤ)=k := Int.natAbs_of_nonneg (by omega)
      have ord : (k.natAbs:ℤ)≤((a+b).natAbs:ℤ) := by exact_mod_cast H
      rw [this,←Int.abs_eq_natAbs] at ord
      have cap := abs_le.mpr plus
      omega
    rw [scale,Int.natAbs_mul]
    have tp : 0<t.natAbs := Int.natAbs_pos.mpr (fun h => ta (h ▸ dvd_zero _))
    have wn : 1<w.natAbs := by
      have H := Int.natAbs_of_nonneg (show 0≤w by omega); omega
    simpa using Nat.mul_lt_mul_of_pos_left wn tp
  obtain ⟨r,s,ha,hb⟩ := parametrized cop norm3 ab3 am norm
  let L := r+s
  let M := r-2*s
  let P := 2*r-s
  have LM := factor_coprime cop ha hb sum3
  have add : L+M=P := by dsimp [L,M,P];ring
  have LP : IsCoprime L P := by
    obtain ⟨i,j,h⟩ := LM; exact ⟨i-j,j,by change (i-j)*(r+s)+j*(2*r-s)=1;linear_combination h⟩
  have MP : IsCoprime M P := by
    obtain ⟨i,j,h⟩ := LM; exact ⟨j-i,i,by change (j-i)*(r-2*s)+i*(2*r-s)=1;linear_combination h⟩
  have prod : L*M*P=k*t^3 := by rw [←sum,ha,hb,sum_factors]
  have parts := concentrate L M P t LM LP MP add prod
  have out : ∃ x y h : ℤ, IsCoprime x y ∧ ¬3∣x ∧ ¬3∣y ∧ ¬3∣h ∧
      x^3+y^3=k*h^3 ∧ h.natAbs≤t.natAbs := by
    rcases parts with hl|hm|hp'
    · have h := descend_factors kn (t:= -t) (by simpa using ta) MP.symm.neg_right LP.symm LM.symm.neg_left
        (show P+-M=L by omega) hl (show P*(-M)*L=k*(-t)^3 by linear_combination -prod)
      simpa using h
    · have h := descend_factors kn (t:= -t) (by simpa using ta) LP.symm.neg_right MP.symm LM.neg_left
        (show P+-L=M by omega) hm (show P*(-L)*M=k*(-t)^3 by linear_combination -prod)
      simpa using h
    · exact descend_factors kn ta LM LP MP add hp' prod
  obtain ⟨x,y,h,c,xx,yy,hh,E,B⟩ := out
  exact ⟨x,y,h,c,xx,yy,hh,E,B.trans_lt bound⟩

/-- On any primitive 3-unit input with coefficient an inert prime power
greater than two, the next such input has strictly smaller denominator. -/
theorem smaller {p : ℕ} (hp : p.Prime) (pm : p%3=2) {e : ℕ}
    (big : 2<(p:ℤ)^e) {a b u : ℤ} (cop : IsCoprime a b)
    (am : ¬3∣a) (bm : ¬3∣b) (um : ¬3∣u) (eq : a^3+b^3=(p:ℤ)^e*u^3) :
    ∃ x y h : ℤ, IsCoprime x y ∧ ¬3∣x ∧ ¬3∣y ∧ ¬3∣h ∧
      x^3+y^3=(p:ℤ)^e*h^3 ∧ h.natAbs<u.natAbs := by
  have p3 : ¬(3:ℤ)∣p := by
    intro d; have h : 3∣p := by exact_mod_cast d
    have := Nat.mod_eq_zero_of_dvd h; omega
  apply smaller_of_concentration big (fun h => p3 (Int.prime_three.dvd_of_dvd_pow h))
    (inert_coprime hp pm cop).pow_left _ cop am bm um eq
  intro L M P t LM LP MP _ prod
  exact one_factor (Nat.prime_iff_prime_int.mp hp) LP MP LM ⟨t^3,prod⟩

end ThreeCubesResearch.InertResidualDescent
