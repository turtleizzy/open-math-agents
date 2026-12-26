import Dec26Image63Concentration

/-! The ramified residual 9p. Generalize the local concentration argument
to a prime power and a split prime, and clear the factor at three. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors InertResidualDescent EisensteinCube DyadicNorm
open EisensteinResidual QuadraticAlgebra CubicJacobi

private theorem separate_power {m p : ℕ} [Fact p.Prime] (hl : m≠0) (nc : ∀ x : ZMod p, x^3≠m)
    {A B C t : ℤ} (ab : IsCoprime A B) (ac : IsCoprime A C) (bc : IsCoprime B C)
    (rel : A+B=C ∨ A+C=B ∨ B+C=A)
    (pa : (p:ℤ)∣A) (eb : (m:ℤ)∣B) (e : A*B*C=((m:ℤ)*(p:ℤ))*t^3) : False := by
  obtain ⟨a,ha⟩ := pa
  obtain ⟨b,hb⟩ := eb
  have eq : a*b*C=t^3 := by
    apply mul_left_cancel₀ (mul_ne_zero (by exact_mod_cast hl : (m:ℤ)≠0) (show (p:ℤ)≠0 by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero))
    rw [ha,hb] at e; linear_combination e
  obtain ⟨v,w,c,hv,hw,hc,_⟩ := three_factors (k:=1) (by decide)
    ((ab.of_isCoprime_of_dvd_left (show a∣A from ⟨p,by rw [ha];ring⟩)).of_isCoprime_of_dvd_right
      (show b∣B from ⟨m,by rw [hb];ring⟩))
    (ac.of_isCoprime_of_dvd_left (show a∣A from ⟨p,by rw [ha];ring⟩))
    (bc.of_isCoprime_of_dvd_left (show b∣B from ⟨m,by rw [hb];ring⟩))
    (one_dvd C) (by simpa using eq)
  simp only [one_mul] at hc
  have A0 : (A:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨a,ha⟩
  have B1 : (B:ZMod p)=m*(w:ZMod p)^3 := by rw [hb,hw];push_cast; rfl
  have C1 : (C:ZMod p)=(c:ZMod p)^3 := by rw [hc];push_cast; rfl
  have wn : (w:ZMod p)≠0 := by
    intro z
    have B0 : (B:ZMod p)=0 := by simp [B1,z]
    have PP := Nat.prime_iff_prime_int.mp (Fact.out : Nat.Prime p)
    exact PP.not_isUnit (ab.isUnit_of_dvd' ⟨a,ha⟩ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 B0))
  have sign : (B:ZMod p)=(C:ZMod p) ∨ (B:ZMod p)= -(C:ZMod p) := by
    rcases rel with r|r|r
    · left; have H := congrArg (fun v:ℤ=>(v:ZMod p)) r; simpa [A0] using H
    · left; have H := congrArg (fun v:ℤ=>(v:ZMod p)) r; simpa [A0] using H.symm
    · right; have H := congrArg (fun v:ℤ=>(v:ZMod p)) r; push_cast at H; rw [A0] at H; exact eq_neg_of_add_eq_zero_left H
  rw [B1,C1] at sign
  rcases sign with r|r
  · apply nc ((c:ZMod p)/w); field_simp; linear_combination -r
  · apply nc (-(c:ZMod p)/w); field_simp; linear_combination -r

theorem concentrates_power {ℓ p e : ℕ} (hl : ℓ.Prime) (pp : p.Prime) (ne : p≠ℓ)
    (nc : ∀ x : ZMod p, x^3≠(ℓ:ZMod p)^e) : Concentrates (((ℓ:ℤ)^e)*(p:ℤ)) := by
  let : Fact p.Prime := ⟨pp⟩
  have pp' := Nat.prime_iff_prime_int.mp pp
  have lp := Nat.prime_iff_prime_int.mp hl
  have nn : ℓ^e≠0 := pow_ne_zero _ hl.ne_zero
  have nc' : ∀ x : ZMod p, x^3≠(ℓ^e:ℕ) := by simpa using nc
  have cp : IsCoprime (p:ℤ) (ℓ:ℤ) := pp'.coprime_iff_not_dvd.2 (by
    intro d; have dv : p∣ℓ := by exact_mod_cast d
    exact ne ((Nat.prime_dvd_prime_iff_eq pp hl).mp dv))
  have single {A B C t : ℤ} (ab : IsCoprime A B) (ac : IsCoprime A C) (bc : IsCoprime B C)
      (rel : A+B=C ∨ A+C=B ∨ B+C=A) (eqn : A*B*C=(((ℓ:ℤ)^e)*(p:ℤ))*t^3) (pa : (p:ℤ)∣A) :
      ((ℓ:ℤ)^e)*(p:ℤ)∣A := by
    have ed : (ℓ:ℤ)^e∣A*B*C := ⟨(p:ℤ)*t^3,by linear_combination eqn⟩
    rcases one_factor lp ac bc ab ed with d|d|d
    · exact cp.symm.pow_left.mul_dvd d pa
    · exact separate_power nn nc' ab ac bc rel pa (by push_cast;exact d) (by push_cast;exact eqn)
        |>.elim
    · have flip : A+C=B ∨ A+B=C ∨ C+B=A := by
        rcases rel with h|h|h <;> omega
      exact (separate_power (t:=t) nn nc' ac ab bc.symm flip pa (by push_cast;exact d)
        (by push_cast;linear_combination eqn)).elim
  intro L M P t lm lp mp add prod
  have pd : (p:ℤ)∣L*M*P := ⟨(ℓ:ℤ)^e*t^3,by linear_combination prod⟩
  rcases pp'.dvd_mul.mp pd with d|d
  · rcases pp'.dvd_mul.mp d with d|d
    · exact Or.inl (single lm lp mp (Or.inl add) prod d)
    · exact Or.inr (Or.inl (single lm.symm mp lp (Or.inl (show M+L=P by omega))
        (show M*L*P=((ℓ:ℤ)^e)*(p:ℤ)*t^3 by linear_combination prod) d))
  · exact Or.inr (Or.inr (single lp.symm mp.symm lm (Or.inr (Or.inr add))
      (show P*L*M=((ℓ:ℤ)^e)*(p:ℤ)*t^3 by linear_combination prod) d))

theorem primitive_nine {p a b t : ℤ} (hp : Prime p) (np : ¬3∣p)
    (ht : Least (9*p) t) (he : a^3+b^3=9*p*t^3) : IsCoprime a b := by
  by_contra h
  obtain ⟨q,hq,⟨x,hx⟩,⟨y,hy⟩⟩ := common_prime h
  have pr := Nat.prime_iff_prime_int.mp hq
  have eq : (q:ℤ)^3*(x^3+y^3)=9*p*t^3 := by
    rw [hx,hy] at he
    linear_combination he
  have dv : (q:ℤ)∣t := by
    by_contra h
    have d := (pr.coprime_iff_not_dvd.mpr h).pow_left (m:=3) |>.pow_right (n:=3)
    have dd : (q:ℤ)^3∣9*p := d.dvd_of_dvd_mul_right ⟨_,eq.symm⟩
    have bad : (q:ℤ)^3∣p := by
      by_cases hq3 : q=3
      · rw [hq3] at dd
        obtain ⟨k,hk⟩ := dd
        norm_num at hk
        exact (np ⟨k,by omega⟩).elim
      have ne : ¬(q:ℤ)∣3 := by
        intro h
        exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (by exact_mod_cast h))
      have c := (pr.coprime_iff_not_dvd.mpr ne).pow_left (m:=3) |>.pow_right (n:=2)
      norm_num at c
      exact c.dvd_of_dvd_mul_left dd
    obtain ⟨w,hw⟩ := bad
    have e : p=(q:ℤ)*(q^2*w) := by rw [hw];ring
    have u := (hp.irreducible.isUnit_or_isUnit e).resolve_left pr.not_isUnit
    exact pr.not_isUnit (isUnit_of_dvd_unit (show (q:ℤ)∣q^2*w from
      dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2:ℕ)≠0)) _) u)
  obtain ⟨w,hw⟩ := dv
  have wn : w≠0 := fun h => ht.1 (by rw [hw,h,mul_zero])
  have eq' : x^3+y^3=9*p*w^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 pr.ne_zero)
    rw [hw] at eq
    linear_combination eq
  have le := ht.2 x y w wn eq'
  rw [hw,Int.natAbs_mul,Int.natAbs_natCast] at le
  exact le.not_gt (by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (Int.natAbs_pos.mpr wn))


theorem concentrate_nine {p : ℕ} (hp : p.Prime) (sp : p%3=1)
    (nc : ∀ x : ZMod p, x^3≠3) : Concentrates (9*(p:ℤ)) := by
  let : Fact p.Prime := ⟨hp⟩
  have n3 : (3:ZMod p)≠0 := by
    exact_mod_cast (show ((3:ℕ):ZMod p)≠0 by
      rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp Nat.prime_three];omega)
  have nn : ∀ x : ZMod p, x^3≠((3:ℕ):ZMod p)^2 := by
    intro x hx
    push_cast at hx
    apply nc (x^2/3)
    rw [div_pow,div_eq_iff (pow_ne_zero _ n3),←pow_mul,mul_comm (2:ℕ),pow_mul,hx]
    ring
  simpa using concentrates_power Nat.prime_three hp (by omega) nn

end ThreeCubesResearch.PrimeImage
