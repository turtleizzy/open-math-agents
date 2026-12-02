import PrimeCofactorTargets
import CubicResidueLifts

/-! Primitive integral points in the prime-cofactor family outside the nine flex rulings at 19. -/
namespace ThreeCubesResearch.NonflexPrimeCofactors

open SumOfThreeCubes PrimeCofactorTargets PrimeDenominatorForms PrimeDenominatorClasses

private theorem glue {a b : ℕ} (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (x y : ℤ) :
    ∃ z : ℤ, 0<z ∧ z≡x [ZMOD (a:ℤ)] ∧ z≡y [ZMOD (b:ℤ)] := by
  have cop : IsCoprime (a:ℤ) (b:ℤ) := Int.isCoprime_iff_nat_coprime.2 (by simpa using hab)
  obtain ⟨s,t,e⟩ := cop
  let w := x+s*a*(y-x)
  let m := (a:ℤ)*b
  have hm : 0 < m := by dsimp [m]; positivity
  have wm : w%m+m ≡ w [ZMOD m] := by simp [Int.ModEq]
  have wa : w≡x [ZMOD (a:ℤ)] := Int.modEq_iff_dvd.2 ⟨-s*(y-x),by dsimp [w]; ring⟩
  have wb : w≡y [ZMOD (b:ℤ)] := Int.modEq_iff_dvd.2 ⟨t*(y-x),by dsimp [w]; linear_combination -(y-x)*e⟩
  have hw : 0≤w%m := Int.emod_nonneg _ hm.ne'
  exact ⟨w%m+m,by omega,(wm.of_dvd (dvd_mul_right ..)).trans wa,
    (wm.of_dvd (dvd_mul_left ..)).trans wb⟩

private theorem seed (s : ℤ) (K : ℕ) (hk : K≠0) (d : 19∣K) :
    ∃ a b c : ℤ, 0<a ∧ 0<b ∧ 0<c ∧ a≡1 [ZMOD 19] ∧ b≡4 [ZMOD 19] ∧ c≡5 [ZMOD 19] ∧
      a^3+b^3+c^3≡114*s [ZMOD (K:ℤ)] := by
  let e := K.factorization 19
  let P := 19^e
  let Q := K/P
  have factor : P*Q=K := Nat.ordProj_mul_ordCompl_eq_self ..
  have hP : 0<P := by dsimp [P]; positivity
  have hQ : 0<Q := Nat.pos_of_ne_zero fun z => hk (by rw [←factor,z,mul_zero])
  have cop : P.Coprime Q := (Nat.coprime_ordCompl (by decide : Nat.Prime 19) hk).pow_left e
  have divP : (19:ℤ)∣P := by exact_mod_cast Nat.dvd_ordProj_of_dvd hk (by decide : Nat.Prime 19) d
  obtain ⟨u,hu,eq⟩ := CubicResidueLifts.away_three (by decide : Nat.Prime 19) (by decide)
    (f:=1) (r:=114*s-4^3-5^3) ⟨0,1,by ring⟩ ⟨6*s-10,by ring⟩ e
  have eqP : u^3+(4:ℤ)^3+5^3≡114*s [ZMOD (P:ℤ)] := by
    apply Int.modEq_iff_dvd.2
    rw [show (P:ℤ)=(19:ℤ)^e by simp [P]]
    obtain ⟨l,hl⟩ := eq
    exact ⟨19*l,by rw [pow_succ] at hl; linear_combination hl⟩
  have ad : ¬(114*s≡4 [ZMOD 9] ∨ 114*s≡5 [ZMOD 9]) := by
    rintro (h|h) <;> simp [Int.ModEq] at h <;> omega
  obtain ⟨u',v',w',eqQ⟩ := (LocalSolutions.finite_iff (114*s)).2 ad Q hQ.ne'
  let : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨a,ha,ap,aq⟩ := glue hP hQ cop u u'.val
  obtain ⟨b,hb,bp,bq⟩ := glue hP hQ cop 4 v'.val
  obtain ⟨c,hc,cp,cq⟩ := glue hP hQ cop 5 w'.val
  have q := (ZMod.intCast_eq_intCast_iff ((u'.val:ℤ)^3+(v'.val:ℤ)^3+(w'.val:ℤ)^3) (114*s) Q).1
    (by push_cast; simpa using eqQ.symm)
  refine ⟨a,b,c,ha,hb,hc,(ap.of_dvd divP).trans ((Int.modEq_iff_dvd.2 hu).symm),
    bp.of_dvd divP,cp.of_dvd divP,?_⟩
  rw [←factor,Nat.cast_mul]
  apply Int.modEq_iff_dvd.2
  exact (Int.isCoprime_iff_nat_coprime.2 (by simpa using cop) : IsCoprime (P:ℤ) (Q:ℤ)).mul_dvd
    (Int.modEq_iff_dvd.1 ((((ap.pow 3).add (bp.pow 3)).add (cp.pow 3)).trans eqP))
    (Int.modEq_iff_dvd.1 ((((aq.pow 3).add (bq.pow 3)).add (cq.pow 3)).trans q))

/-- Integral representations with three units at 19 in every reduced progression. -/
theorem all_progressions (pv : TranslatedPrimeValues) (M : ℕ) (hm : M≠0) (r : ℤ)
    (hr : IsCoprime (M:ℤ) r) (L : ℕ) :
    ∃ (p : ℕ) (X Y Z : ℤ), p.Prime ∧ max 114 L<p ∧ (p:ZMod M)=r ∧
      X^3+Y^3+Z^3=114*p ∧ ¬(19:ℤ)∣X*Y*Z := by
  obtain ⟨s,hs,sr⟩ := PrimitiveCubicValues.unit_lift (N:=114*M) (mul_ne_zero (by decide) hm)
    (dvd_mul_left M 114) hr
  let K := 114*114*M
  obtain ⟨a,b,c,ha,hb,hc,a19,b19,c19,cong⟩ := seed s K (mul_ne_zero (by decide) hm)
    ((show 19∣114*114 by decide).trans (dvd_mul_right ..))
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.1 cong.symm
  let g := s+(114:ℤ)*M*w
  have identity : a^3+b^3+c^3=114*g := by dsimp [K] at hw; dsimp [g]; linear_combination hw
  have gne : g≠0 := by
    intro h
    rw [h,mul_zero] at identity
    have pos : 0<a^3+b^3+c^3 := by positivity
    omega
  have cs : IsCoprime ((114:ℤ)*M) s := by exact_mod_cast hs
  obtain ⟨i,j,e⟩ := cs
  have cg : (i-j*w)*(114*M)+j*g=1 := by dsimp [g]; linear_combination e
  have copN : IsCoprime (114:ℤ) g := ⟨(i-j*w)*M,j,by linear_combination cg⟩
  have copM : IsCoprime (M:ℤ) g := ⟨(i-j*w)*114,j,by linear_combination cg⟩
  have irr := cofactor_irred (by decide : (114:ℤ)≠0) ha hb gne identity
  have fg : form g (3*c^2) (3*c*114) (114^2) 1 0=g := by simp [form]
  obtain ⟨p,u,v,hp,hl,he,ef⟩ := prime_at_residue pv gne (copN.pow_left.symm) irr M hm 1 0
    (by rw [fg]; exact copM) (max 114 L)
  have pm : (p:ZMod M)=(s:ZMod M) := by simpa [form,g] using he
  refine ⟨p,a*u,b*u,c*u+114*v,hp,hl,pm.trans ((ZMod.intCast_eq_intCast_iff ..).2 sr),?_,?_⟩
  · rw [←ef]; exact cofactor_identity identity u v
  · let : Fact (Nat.Prime 19) := ⟨by decide⟩
    have nz : (u:ZMod 19)≠0 := by
      intro z
      have e := congrArg (Int.castRingHom (ZMod 19)) ef
      simp [form] at e
      norm_num [z] at e
      rw [show (12996:ZMod 19)=0 by decide,zero_mul] at e
      have pd : 19∣p := (CharP.cast_eq_zero_iff (ZMod 19) 19 p).1 e.symm
      exact (by omega : p≠19) ((Nat.prime_dvd_prime_iff_eq (by decide) hp).1 pd).symm
    have aa := (ZMod.intCast_eq_intCast_iff ..).2 a19
    have bb := (ZMod.intCast_eq_intCast_iff ..).2 b19
    have cc := (ZMod.intCast_eq_intCast_iff ..).2 c19
    intro dv
    have zd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).2 dv
    push_cast at zd
    norm_num at aa bb cc
    simp only [aa,bb,cc,one_mul,show (114:ZMod 19)=0 by decide,zero_mul,add_zero] at zd
    exact (mul_ne_zero (mul_ne_zero nz (mul_ne_zero (by decide : (4:ZMod 19)≠0) nz))
      (mul_ne_zero (by decide : (5:ZMod 19)≠0) nz)) zd

#print axioms all_progressions
end ThreeCubesResearch.NonflexPrimeCofactors
