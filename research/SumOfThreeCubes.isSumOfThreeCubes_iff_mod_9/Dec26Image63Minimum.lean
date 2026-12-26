import Dec26Image63Norm

/-! The exact test at two and a bound at three for a least-denominator rational
pair on a prime Fermat residual in the class seven modulo nine. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors EisensteinCube DyadicNorm CubicJacobi
open EisensteinResidual QuadraticAlgebra

theorem primary {p a b t : ℤ} (hp : Prime p) (big : 2<p) (hd : TwoClass p)
    (hab : IsCoprime a b) (ht : Least p t) (he : a^3+b^3=p*t^3)
    {A : Eis} (ha : A.norm=p) (hi : 3∣A.im) :
    (2∣t → 2∣A.im) ∧ (9∣t → 9∣A.im) := by
  obtain ⟨u,v,L,d,ch,hn,hv,cp,eq,div,h₂,h₉⟩ := extract hp big hd hab ht he
  let C : Eis := ⟨u,v⟩
  have nc : C.norm=Q u v := norm_formula C
  have co : IsCoprime C (star C) :=
    conjugates_coprime ch (Int.prime_three.coprime_iff_not_dvd.mpr hn)
  have aux : ∀ B D : Eis, C=D*B → D.norm=p → 3∣D.im →
      (2∣t → 2∣D.im) ∧ (9∣t → 9∣D.im) := by
    intro B D e hn' hi'
    obtain ⟨i,j⟩ := quotient (L:=L) (d:=d) (A:=D) (B:=B) hp (by rw [←e];exact co)
      (by rw [←e,nc];exact hn) (by rw [←e];exact hv) (by rw [←e,nc];exact cp)
      (by rw [←e,nc];exact eq) hn' hi'
    rw [←e] at i j
    exact ⟨fun h => i (h₂ h),fun h => j (h₉ h)⟩
  obtain ⟨B,e|e⟩ := factor_primary hp A C ha (by rw [nc];exact div)
  · exact aux B A e ha hi
  · simpa using aux B (star A) e (by simpa using ha) (by simpa using hi)

theorem least_primitive {p a b t : ℤ} (hp : Prime p)
    (ht : Least p t) (he : a^3+b^3=p*t^3) : IsCoprime a b := by
  by_contra h
  obtain ⟨q,hq,⟨x,hx⟩,⟨y,hy⟩⟩ := common_prime h
  have pr := Nat.prime_iff_prime_int.mp hq
  have eq : (q:ℤ)^3*(x^3+y^3)=p*t^3 := by
    rw [hx,hy] at he
    linear_combination he
  have dv : (q:ℤ)∣t := by
    by_contra h
    have d := (pr.coprime_iff_not_dvd.mpr h).pow_left (m:=3) |>.pow_right (n:=3)
    have bad : (q:ℤ)^3∣p := d.dvd_of_dvd_mul_right ⟨_,eq.symm⟩
    obtain ⟨w,hw⟩ := bad
    have e : p=(q:ℤ)*(q^2*w) := by rw [hw];ring
    have u := (hp.irreducible.isUnit_or_isUnit e).resolve_left pr.not_isUnit
    exact pr.not_isUnit (isUnit_of_dvd_unit (show (q:ℤ)∣q^2*w from
      dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2:ℕ)≠0)) _) u)
  obtain ⟨w,hw⟩ := dv
  have wn : w≠0 := fun h => ht.1 (by rw [hw,h,mul_zero])
  have eq' : x^3+y^3=p*w^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 pr.ne_zero)
    rw [hw] at eq
    linear_combination eq
  have le := ht.2 x y w wn eq'
  rw [hw,Int.natAbs_mul,Int.natAbs_natCast] at le
  exact le.not_gt (by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (Int.natAbs_pos.mpr wn))

def MinimalPair (p : ℕ) (x y : ℚ) : Prop :=
  x^3+y^3=(p:ℚ) ∧ ∀ u v : ℚ, u^3+v^3=(p:ℚ) → x.den ≤ u.den

theorem minimal {p : ℕ} (h : ∃ x y : ℚ, x^3+y^3=(p:ℚ)) :
    ∃ x y : ℚ, MinimalPair p x y := by
  classical
  have H : ∃ n : ℕ, ∃ x y : ℚ, x^3+y^3=(p:ℚ) ∧ x.den=n := by
    obtain ⟨x,y,eq⟩ := h
    exact ⟨_,x,y,eq,rfl⟩
  obtain ⟨x,y,e,hx⟩ := Nat.find_spec H
  exact ⟨x,y,e,fun u v hu => hx ▸ Nat.find_min' H ⟨u,v,hu,rfl⟩⟩

theorem clear {p : ℕ} {x y : ℚ} (h : MinimalPair p x y) :
    x.den=y.den ∧ Least p (x.den:ℤ) ∧ x.num^3+y.num^3=(p:ℤ)*(x.den:ℤ)^3 := by
  have den : x.den=y.den := by
    apply Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0)
    have he : x^3=((p:ℤ):ℚ)-y^3 := eq_sub_iff_add_eq.mpr (by simpa using h.1)
    simpa only [Rat.intCast_sub_den,Rat.den_pow] using congrArg Rat.den he
  refine ⟨den,⟨by exact_mod_cast x.den_ne_zero,?_⟩,?_⟩
  · intro a b d hd eq
    have e : ((a:ℚ)/d)^3+((b:ℚ)/d)^3=(p:ℚ) := by
      rw [div_pow,div_pow,←add_div,div_eq_iff (pow_ne_zero 3 (by exact_mod_cast hd : (d:ℚ)≠0))]
      exact_mod_cast eq
    have le := h.2 _ _ e
    rw [←Rat.divInt_eq_div] at le
    rw [Int.natAbs_natCast]
    exact le.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a d)))
  · apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [←Rat.mul_den_eq_num,←Rat.mul_den_eq_num,←den,←h.1]
    ring

theorem primary_minimal {p : ℕ} (hp : p.Prime) (hp7 : p%9=7)
    {x y : ℚ} (h : MinimalPair p x y) {A : Eis} (ha : A.norm=(p:ℤ)) (hi : 3∣A.im) :
    (2∣x.den → 2∣A.im) ∧ (9∣x.den → 9∣A.im) := by
  obtain ⟨_,ht,eq⟩ := clear h
  have pr := Nat.prime_iff_prime_int.mp hp
  have hd : TwoClass (p:ℤ) := by unfold TwoClass;omega
  obtain ⟨h₂,h₉⟩ := primary pr (by omega) hd (least_primitive pr ht eq) ht eq ha hi
  exact ⟨fun d => h₂ (by exact_mod_cast d),fun d => h₉ (by exact_mod_cast d)⟩

theorem jacobi_generator {p : ℕ} (hp : p.Prime) (h : p%3=1) :
    ∃ A : Eis, A.norm=(p:ℤ) ∧ 3∣A.im := by
  let : Fact p.Prime := ⟨hp⟩
  have dv : 3 ∣ Fintype.card (ZMod p)-1 := by rw [ZMod.card];omega
  obtain ⟨χ,ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) dv primitive_root
  exact ⟨jacobiSum χ χ,norm_sum ho,im_three (ho ▸ pow_orderOf_eq_one χ) dv⟩

theorem min_iff {p : ℕ} (hp : p.Prime) (hp7 : p%9=7)
    {x y : ℚ} (h : MinimalPair p x y) :
    (2∣x.den ↔ Principal p) ∧ (9∣x.den → ∃ a b : ℤ, 4*(p:ℤ)=a^2+243*b^2) := by
  obtain ⟨A,ha,hi⟩ := jacobi_generator hp (by omega)
  obtain ⟨h₂,h₉⟩ := primary_minimal hp hp7 h ha hi
  have odd : ¬2∣(p:ℤ) := by have := hp.eq_two_or_odd;omega
  refine ⟨⟨fun d => ?_,fun hp' => ?_⟩,fun d => ?_⟩
  · have := h₂ d
    obtain ⟨b,hb⟩ := (show 6∣A.im by omega)
    exact ⟨A.re-3*b,b,by rw [←ha,norm_formula,hb];ring⟩
  · by_contra hd
    obtain ⟨q,hq,_,dv,nq⟩ := missing_prime (show TwoClass (p:ℤ) by unfold TwoClass;omega)
      odd (y:=y) (by simpa using h.1) hd
    have qp : q∣p := by exact_mod_cast dv
    have e : q=p := ((Nat.dvd_prime hp).mp qp).resolve_left hq.ne_one
    exact nq (e.symm ▸ hp')
  · obtain ⟨b,hb⟩ := h₉ d
    exact ⟨2*A.re-9*b,b,by rw [←ha,norm_formula,hb];ring⟩

theorem exists_odd_iff {p : ℕ} (hp : p.Prime) (hp7 : p%9=7)
    (h : ∃ x y : ℚ, x^3+y^3=(p:ℚ)) :
    (∃ x y : ℚ, x^3+y^3=(p:ℚ) ∧ ¬2∣x.den ∧ ¬2∣y.den) ↔ ¬Principal p := by
  constructor
  · rintro ⟨x,y,he,hx,_⟩
    have odd : ¬2∣(p:ℤ) := by have := hp.eq_two_or_odd;omega
    obtain ⟨q,hq,_,dv,nq⟩ := missing_prime (show TwoClass (p:ℤ) by unfold TwoClass;omega)
      odd (x:=x) (y:=y) (by simpa using he) hx
    have qp : q∣p := by exact_mod_cast dv
    have e : q=p := ((Nat.dvd_prime hp).mp qp).resolve_left hq.ne_one
    exact e ▸ nq
  · intro np
    obtain ⟨x,y,hm⟩ := minimal h
    have hx : ¬2∣x.den := fun d => np ((min_iff hp hp7 hm).1.mp d)
    exact ⟨x,y,hm.1,hx,(clear hm).1 ▸ hx⟩

end ThreeCubesResearch.PrimeImage
