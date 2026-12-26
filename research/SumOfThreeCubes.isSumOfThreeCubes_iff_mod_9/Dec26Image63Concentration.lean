import Dec26Image63Prime
import Mathlib.Algebra.Squarefree.Basic

/-! Generalize the argument in TwoPrimeConcentration to arbitrary products ℓp.
Include variants of the prime-level primitivity and factorization lemmas. -/
namespace ThreeCubesResearch.PrimeImage
open InertResidualFactors InertResidualDescent EisensteinCube DyadicNorm
open EisensteinResidual QuadraticAlgebra

private theorem separate {ℓ p : ℕ} [Fact p.Prime] (hl : ℓ.Prime) (nc : ∀ x : ZMod p, x^3≠ℓ)
    {A B C t : ℤ} (ab : IsCoprime A B) (ac : IsCoprime A C) (bc : IsCoprime B C)
    (rel : A+B=C ∨ A+C=B ∨ B+C=A)
    (pa : (p:ℤ)∣A) (eb : (ℓ:ℤ)∣B) (e : A*B*C=((ℓ:ℤ)*(p:ℤ))*t^3) : False := by
  obtain ⟨a,ha⟩ := pa
  obtain ⟨b,hb⟩ := eb
  have eq : a*b*C=t^3 := by
    apply mul_left_cancel₀ (mul_ne_zero (by exact_mod_cast hl.ne_zero : (ℓ:ℤ)≠0) (show (p:ℤ)≠0 by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero))
    rw [ha,hb] at e; linear_combination e
  obtain ⟨v,w,c,hv,hw,hc,_⟩ := three_factors (k:=1) (by decide)
    ((ab.of_isCoprime_of_dvd_left (show a∣A from ⟨p,by rw [ha];ring⟩)).of_isCoprime_of_dvd_right
      (show b∣B from ⟨ℓ,by rw [hb];ring⟩))
    (ac.of_isCoprime_of_dvd_left (show a∣A from ⟨p,by rw [ha];ring⟩))
    (bc.of_isCoprime_of_dvd_left (show b∣B from ⟨ℓ,by rw [hb];ring⟩))
    (one_dvd C) (by simpa using eq)
  simp only [one_mul] at hc
  have A0 : (A:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨a,ha⟩
  have B1 : (B:ZMod p)=ℓ*(w:ZMod p)^3 := by rw [hb,hw];push_cast; rfl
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

theorem concentrates_product {ℓ p : ℕ} (hl : ℓ.Prime) (pp : p.Prime) (ne : p≠ℓ)
    (nc : ∀ x : ZMod p, x^3≠ℓ) : Concentrates ((ℓ:ℤ)*(p:ℤ)) := by
  let : Fact p.Prime := ⟨pp⟩
  have pp' := Nat.prime_iff_prime_int.mp pp
  have lp := Nat.prime_iff_prime_int.mp hl
  have cp : IsCoprime (p:ℤ) (ℓ:ℤ) := pp'.coprime_iff_not_dvd.2 (by
    intro d; have dv : p∣ℓ := by exact_mod_cast d
    exact ne ((Nat.prime_dvd_prime_iff_eq pp hl).mp dv))
  have single {A B C t : ℤ} (ab : IsCoprime A B) (ac : IsCoprime A C) (bc : IsCoprime B C)
      (rel : A+B=C ∨ A+C=B ∨ B+C=A) (e : A*B*C=((ℓ:ℤ)*(p:ℤ))*t^3) (pa : (p:ℤ)∣A) :
      (ℓ:ℤ)*(p:ℤ)∣A := by
    have ed : (ℓ:ℤ)∣A*B*C := ⟨(p:ℤ)*t^3,by linear_combination e⟩
    rcases lp.dvd_mul.mp ed with d|d
    · rcases lp.dvd_mul.mp d with d|d
      · exact cp.symm.mul_dvd d pa
      · exact (separate hl nc ab ac bc rel pa d e).elim
    · have flip : A+C=B ∨ A+B=C ∨ C+B=A := by
        rcases rel with h|h|h <;> omega
      exact (separate hl nc ac ab bc.symm flip pa d (show A*C*B=(ℓ:ℤ)*(p:ℤ)*t^3 by linear_combination e)).elim
  intro L M P t lm lp mp add prod
  have pd : (p:ℤ)∣L*M*P := ⟨ℓ*t^3,by linear_combination prod⟩
  rcases pp'.dvd_mul.mp pd with d|d
  · rcases pp'.dvd_mul.mp d with d|d
    · exact Or.inl (single lm lp mp (Or.inl add) prod d)
    · exact Or.inr (Or.inl (single lm.symm mp lp (Or.inl (show M+L=P by omega))
        (show M*L*P=(ℓ:ℤ)*(p:ℤ)*t^3 by linear_combination prod) d))
  · exact Or.inr (Or.inr (single lp.symm mp.symm lm (Or.inr (Or.inr add))
      (show P*L*M=(ℓ:ℤ)*(p:ℤ)*t^3 by linear_combination prod) d))

theorem primitive_squarefree {p a b t : ℤ} (hp : Squarefree p)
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
    exact pr.not_isUnit (hp q (dvd_trans (show (q:ℤ)*q∣(q:ℤ)^3 from ⟨q,by ring⟩) bad))
  obtain ⟨w,hw⟩ := dv
  have wn : w≠0 := fun h => ht.1 (by rw [hw,h,mul_zero])
  have eq' : x^3+y^3=p*w^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 pr.ne_zero)
    rw [hw] at eq
    linear_combination eq
  have le := ht.2 x y w wn eq'
  rw [hw,Int.natAbs_mul,Int.natAbs_natCast] at le
  exact le.not_gt (by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (Int.natAbs_pos.mpr wn))

theorem factor_unmarked {p w : ℤ} {C A : Eis} (hp : Prime p) (co : IsCoprime C (star C))
    (hn : ¬3∣C.norm) (hc : 3∣C.im) (hw : C.norm=p*w^3)
    (ha : A.norm=p) (hi : 3∣A.im) :
    ∃ B : Eis, C=A*B^3 ∨ C=star A*B^3 := by
  have aux : ∀ D B : Eis, D.norm=p → 3∣D.im → C=D*B → ∃ W : Eis, B=W^3 := by
    intro D B nd id e
    have cb : IsCoprime B (star B) := by
      apply (co.of_isCoprime_of_dvd_left
        (show B∣C by rw [e];exact dvd_mul_left _ _)).of_isCoprime_of_dvd_right
      rw [e,star_mul]
      exact dvd_mul_right _ _
    rw [e,map_mul] at hn hw
    have nb : ¬3∣B.norm := fun h => hn (dvd_mul_of_dvd_right h _)
    have im : 3∣B.im := im_cancel id (by rw [←e];exact hc) (fun h => hn (dvd_mul_of_dvd_left h _))
    apply pure_cube cb nb im (w:=w)
    rw [nd] at hw
    exact mul_left_cancel₀ hp.ne_zero hw
  obtain ⟨B,h|h⟩ := factor_primary hp A C ha ⟨w^3,hw⟩
  · obtain ⟨W,hW⟩ := aux A B ha hi h
    exact ⟨W,Or.inl (by rw [h,hW])⟩
  · obtain ⟨W,hW⟩ := aux (star A) B (by simpa using ha) (by simpa using hi) h
    exact ⟨W,Or.inr (by rw [h,hW])⟩

theorem divide_unmarked {p N L t : ℤ} (hp : Prime p) (h : ¬IsCoprime p N)
    (cl : IsCoprime N L) (e : N*L=p*t^3) :
    ∃ u w : ℤ, L=u^3 ∧ N=p*w^3 ∧ t=u*w := by
  have dv : p∣N := by_contradiction fun d => h (hp.coprime_iff_not_dvd.mpr d)
  obtain ⟨u,v,w,hL,hv,hn,ht⟩ :=
    three_factors hp.ne_zero isCoprime_one_right cl.symm isCoprime_one_left dv
      (show L*1*N=p*t^3 by rw [mul_one,mul_comm L,e])
  have v1 : v=1 := (show Odd 3 by decide).pow_injective (by change v^3=(1:ℤ)^3;rw [←hv,one_pow])
  exact ⟨u,w,hL,hn,by rw [ht,v1,mul_one]⟩

end ThreeCubesResearch.PrimeImage
