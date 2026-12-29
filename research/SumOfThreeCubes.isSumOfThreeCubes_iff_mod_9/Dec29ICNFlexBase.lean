import Dec29ICNSectionHit
/-! The level-variable norm over a coefficient field with a primitive third root of unity. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section.Flex
open Polynomial

variable {K : Type*} [Field K] {r : K}

def Split (f : K[X]) : Prop := ∃ (k : K) (a b c : K[X]), f=C k * norm X a b c

theorem split_mul_cube {f : K[X]} (h : Split f) (g : K[X]) : Split (g^3*f) := by
  obtain ⟨k,a,b,c,rfl⟩ := h
  exact ⟨k,g*a,g*b,g*c,by unfold norm; ring⟩

theorem pack_all (g : K[X]) : ∃ a b c, g = pack a b c := by
  induction g using Polynomial.induction_on with
  | C a => exact ⟨C a,0,0,by simp [pack]⟩
  | add p q hp hq =>
    obtain ⟨a,b,c,rfl⟩ := hp
    obtain ⟨d,e,f,rfl⟩ := hq
    refine ⟨a+d,b+e,c+f,?_⟩
    simp only [pack,add_comp]
    ring
  | monomial n a ih =>
    obtain ⟨p,q,r,h⟩ := ih
    refine ⟨X*r,p,q,?_⟩
    rw [pow_succ,← mul_assoc,h]
    simp only [pack,mul_comp,X_comp]
    ring

private theorem rotate (a b c : K[X]) (r : K) (h : r^3=1) :
    (pack a b c).comp (C r * X)=
     a.comp (X^3)+C r*X*b.comp (X^3)+(C r)^2*X^2*c.comp (X^3) := by
  have hr : (C r * X)^3 = (X^3:K[X]) := by rw [mul_pow,← map_pow,h,map_one,one_mul]
  simp only [pack,add_comp,mul_comp,pow_comp,comp_assoc,X_comp,hr,mul_pow]

private theorem conjugates (a b c : K[X]) {r : K} (hr : IsPrimitiveRoot r 3) :
    (norm X a b c).comp (X^3) =
     (pack a b c)*(pack a b c).comp (C r*X)*(pack a b c).comp (C (r^2)*X) := by
  have e := hr.pow_eq_one
  have s : r^2+r+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hr.ne_one (by decide)))
    linear_combination e
  have ee : (r^2)^3=1 := by rw [pow_right_comm,e,one_pow]
  have rs : (C r)^2+C r+1=(0:K[X]) := by
    simpa using congrArg (C : K →+* K[X]) s
  have sq : ((C r)^2)^2=(C r:K[X]) := by
    rw [← map_pow,← map_pow,← pow_mul,show 2*2=3+1 by decide,pow_succ,e,one_mul]
  rw [rotate a b c r e,rotate a b c (r^2) ee,map_pow,sq]
  simp only [norm,add_comp,sub_comp,mul_comp,pow_comp,X_comp,ofNat_comp,Nat.cast_ofNat]
  exact norm_conj X _ _ _ _ rs


theorem norm_pack (hr : IsPrimitiveRoot r 3) (a b c : K[X]) (nz : pack a b c ≠ 0) :
    norm X a b c ≠ 0 ∧ (norm X a b c).natDegree = (pack a b c).natDegree := by
  let g := pack a b c
  let F := norm X a b c
  have gn : g≠0 := nz
  have rn := hr.ne_zero (by decide)
  have h : F.comp (X^3)=g*g.comp (C r*X)*g.comp (C (r^2)*X) := conjugates a b c hr
  have aux (s : K) (hs : s≠0) : g.comp (C s*X)≠0 := by
    intro he
    have hh := ((comp_eq_zero_iff.mp he).resolve_left gn).2
    have := congrArg natDegree hh
    rw [natDegree_C_mul hs,natDegree_X,natDegree_C] at this
    omega
  have hn := mul_ne_zero (mul_ne_zero gn (aux r rn)) (aux _ (pow_ne_zero 2 rn))
  refine ⟨?_,?_⟩
  · intro eq
    apply hn
    rw [←h]
    simp [F,eq]
  have deg := congrArg natDegree h
  rw [natDegree_comp,natDegree_pow,natDegree_X,
    natDegree_mul (mul_ne_zero gn (aux r rn)) (aux _ (pow_ne_zero 2 rn)),
    natDegree_mul gn (aux r rn),natDegree_comp,natDegree_comp,
    natDegree_C_mul rn,natDegree_C_mul (pow_ne_zero 2 rn),natDegree_X] at deg
  change F.natDegree = g.natDegree
  omega

theorem split_root (hr : IsPrimitiveRoot r 3) {f : K[X]} (hf : f ≠ 0) (w : AdjoinRoot f)
    (hw : w^3=AdjoinRoot.root f) : Split f := by
  let pb := AdjoinRoot.powerBasis hf
  let : Module.Finite K (AdjoinRoot f) := pb.finite
  have hn := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R:=K) w)
  have bound := minpoly.natDegree_le (A:=K) w
  rw [pb.finrank,AdjoinRoot.powerBasis_dim] at bound
  have hz := minpoly.aeval K w
  obtain ⟨a,b,c,h⟩ := pack_all (minpoly K w)
  rw [h] at hn bound hz
  have ⟨nne,ndeg⟩ := norm_pack hr a b c hn
  have dv : f ∣ norm X a b c := by
    apply AdjoinRoot.mk_eq_zero.mp
    simp only [pack,map_add,map_mul,map_pow,aeval_X,aeval_comp] at hz
    rw [←AdjoinRoot.aeval_eq]
    simp only [norm,map_add,map_mul,map_pow,map_sub,aeval_X,map_ofNat,←hw]
    change norm (w^3) (aeval (w^3) a) (aeval (w^3) b) (aeval (w^3) c) = 0
    rw [norm_divisor,hz,zero_mul]
  have ass := (associated_of_dvd_of_natDegree_le dv nne (ndeg.le.trans bound)).symm
  obtain ⟨u,hu⟩ := ass
  obtain ⟨k,_,hk⟩ := Polynomial.isUnit_iff.mp u.isUnit
  exact ⟨k,a,b,c,by rw [hk,mul_comm,hu]⟩

theorem split_regular (hr₀ : IsPrimitiveRoot r 3) {A S D : K[X]} (ha : A≠0) (hc : IsCoprime A D)
    (dv : A ∣ S^3-X*D^3) : Split A := by
  obtain ⟨g,h,q⟩ := hc
  have hr := congrArg (AdjoinRoot.mk A) q
  simp only [map_add,map_mul,map_one,AdjoinRoot.mk_self,mul_zero,zero_add] at hr
  have eq := AdjoinRoot.mk_eq_zero.mpr dv
  simp only [map_sub,map_pow,map_mul,AdjoinRoot.mk_X,sub_eq_zero] at eq
  apply split_root hr₀ ha ((AdjoinRoot.mk A) S * (AdjoinRoot.mk A) h)
  rw [mul_pow,eq,mul_assoc,← mul_pow,mul_comm _ ((AdjoinRoot.mk A) h),hr,one_pow,mul_one]

theorem split_product (hr₀ : IsPrimitiveRoot r 3) {A B S D : K[X]} (ha : A≠0)
    (eq : A*B=S^3-X*D^3)
    (pr : ∀ g : K[X], Prime g → g ∣ A → g ∣ D → ¬g ∣ B) : Split A := by
  induction k : A.natDegree using Nat.strong_induction_on generalizing A S D with
  | h k ih =>
    by_cases cop : IsCoprime A D
    · exact split_regular hr₀ ha cop ⟨B,eq.symm⟩
    obtain ⟨g,hg,ga,gd⟩ : ∃ g : K[X], Prime g ∧ g ∣ A ∧ g ∣ D := by
      by_contra! h
      exact cop (isCoprime_of_prime_dvd (fun e => ha e.1) h)
    have gb := hg.coprime_iff_not_dvd.mpr (pr g hg ga gd)
    have gs : g ∣ S := by
      apply hg.dvd_of_dvd_pow (n:=3)
      rw [show S^3=A*B+X*D^3 by linear_combination -eq]
      exact dvd_add (dvd_mul_of_dvd_left ga _) (dvd_mul_of_dvd_right (dvd_pow gd (by decide)) _)
    obtain ⟨s,hs⟩ := gs
    obtain ⟨d,hd⟩ := gd
    rw [hs,hd,mul_pow,mul_pow,
      show g^3*s^3-X*(g^3*d^3)=g^3*(s^3-X*d^3) by ring] at eq
    have powa : g^3 ∣ A := gb.pow_left.dvd_of_dvd_mul_right ⟨_,eq⟩
    obtain ⟨a,h⟩ := powa
    rw [h] at eq ha
    have anl := (mul_ne_zero_iff.mp ha).2
    rw [h]
    apply split_mul_cube
    rw [h,natDegree_mul (pow_ne_zero 3 hg.ne_zero) anl,natDegree_pow] at k
    have lh := hg.irreducible.natDegree_pos
    rw [mul_assoc] at eq
    refine ih _ (show a.natDegree < _ by omega) anl (S:=s) (D:=d)
      (mul_left_cancel₀ (pow_ne_zero 3 hg.ne_zero) eq) ?_ rfl
    intro l hl la ld
    exact pr l hl (by rw [h]; exact dvd_mul_of_dvd_right la _) (by rw [hd]; exact dvd_mul_of_dvd_right ld _)

theorem split_specialize {g : K[X]} (s : Split g) (p : K) :
    ∃ a b c : K, g.eval 0 ≠ 0 → g.eval p=g.eval 0 * norm p a b c := by
  obtain ⟨k,a,b,c,h⟩ := s
  refine ⟨a.eval p/a.eval 0,b.eval p/a.eval 0,c.eval p/a.eval 0,?_⟩
  rw [h]
  simp only [norm,eval_mul,eval_pow,eval_C,eval_X,eval_sub,eval_add,eval_ofNat]
  intro hn
  have an : a.eval 0 ≠ 0 := by intro ha; simp [ha] at hn
  field_simp
  ring

#print axioms norm_pack
#print axioms split_product
#print axioms split_specialize
end ThreeCubesResearch.ICN.Section.Flex
