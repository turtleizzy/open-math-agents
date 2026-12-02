import LocalSolutions
import PrimeDenominatorClasses
import PrimitiveCubicValues

/-! First-power prime cofactors. None of the three integral coordinates is obtained
by dividing a representation of n*p^3 by p. -/
namespace ThreeCubesResearch.PrimeCofactorTargets

open SumOfThreeCubes PrimeDenominatorForms PrimeDenominatorClasses BinaryTangent

theorem cofactor_identity {N a b c g : ℤ} (h : a^3+b^3+c^3=N*g) (u v : ℤ) :
    (a*u)^3+(b*u)^3+(c*u+N*v)^3 =
      N*form g (3*c^2) (3*c*N) (N^2) u v := by
  unfold form
  linear_combination u^3*h

theorem cofactor_irred {N a b c g : ℤ} (n : N≠0) (ha : 0<a) (hb : 0<b)
    (hg : g≠0) (h : a^3+b^3+c^3=N*g) :
    Irreducible (polynomial g (3*c^2) (3*c*N) (N^2)) := by
  apply irred_of_nonzero hg
  intro u v hv eq
  have e := cofactor_identity h u v
  rw [eq,mul_zero] at e
  by_cases hu : u=0
  · subst u
    have zz : (N*v)^3≠0 := pow_ne_zero _ (mul_ne_zero n hv)
    exact zz (by simpa using e)
  have h1 : a*u≠0 := mul_ne_zero ha.ne' hu
  have h2 : b*u≠0 := mul_ne_zero hb.ne' hu
  have h3 : c*u+N*v≠0 := by
    intro z
    have hh : (a^3+b^3)*u^3=0 := by rw [z] at e; linear_combination e
    exact (mul_ne_zero (by positivity : a^3+b^3≠0) (pow_ne_zero _ hu)) hh
  exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) _ _ _ h1 h2
    (neg_ne_zero.mpr h3) (by linear_combination e)

/-- Congruence condition s encodes both the local mod-9 condition and an invertible
lift of the desired prime class. The analytic prime-values theorem is explicit. -/
theorem positive_prime_cofactors (pv : TranslatedPrimeValues) (N M : ℕ) (hn : N≠0) (hm : M≠0)
    (s : ℤ) (hs : IsCoprime ((N:ℤ)*M) s)
    (ad : ¬((N:ℤ)*s≡4 [ZMOD 9] ∨ (N:ℤ)*s≡5 [ZMOD 9])) (L : ℕ) :
    ∃ p : ℕ, p.Prime ∧ L<p ∧ (p:ZMod M)=(s:ZMod M) ∧ IsSumOfThreeCubes ((N:ℤ)*p) := by
  let K := N*N*M
  have hK : K≠0 := mul_ne_zero (mul_ne_zero hn hn) hm
  let : NeZero K := ⟨hK⟩
  obtain ⟨av,bv,cv,ec⟩ := (LocalSolutions.finite_iff ((N:ℤ)*s)).2 ad K hK
  let lift (v : ZMod K) : ℤ := (v.val:ℤ)+K
  have lp (v : ZMod K) : 0<lift v := by
    dsimp [lift]
    have : 0<K := Nat.pos_of_ne_zero hK
    positivity
  have lc (v : ZMod K) : (lift v:ZMod K)=v := by
    simp [lift]
  let a := lift av
  let b := lift bv
  let c := lift cv
  have zm : (((N:ℤ)*s:ℤ) : ZMod K)=((a^3+b^3+c^3:ℤ):ZMod K) := by
    push_cast at ec ⊢
    simpa only [a,b,c,lc] using ec
  have ez : (N:ℤ)*s≡a^3+b^3+c^3 [ZMOD (K:ℤ)] :=
    (ZMod.intCast_eq_intCast_iff ..).1 zm
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.1 ez
  let g : ℤ := s+((N:ℤ)*M)*w
  have identity : a^3+b^3+c^3=(N:ℤ)*g := by
    dsimp [K] at hw
    dsimp [g]
    linear_combination hw
  have gne : g≠0 := by
    intro h
    have ap:=lp av
    have bp:=lp bv
    have cp:=lp cv
    rw [h,mul_zero] at identity
    have hpos : 0<a^3+b^3+c^3 := by
      dsimp [a,b,c]
      positivity
    omega
  obtain ⟨i,j,bez⟩ := hs
  have bg : (i-j*w)*((N:ℤ)*M)+j*g=1 := by dsimp [g]; linear_combination bez
  have copN : IsCoprime (N:ℤ) g := ⟨(i-j*w)*M,j,by linear_combination bg⟩
  have copM : IsCoprime (M:ℤ) g := ⟨(i-j*w)*N,j,by linear_combination bg⟩
  have castN : (N:ℤ)≠0 := by exact_mod_cast hn
  have irr := cofactor_irred castN (lp av) (lp bv) gne identity
  have fg : form g (3*c^2) (3*c*N) ((N:ℤ)^2) 1 0=g := by simp [form]
  obtain ⟨p,u,v,hp,hl,he,ef⟩ := prime_at_residue pv gne (copN.pow_left.symm) irr M hm 1 0
    (by rw [fg]; exact copM) L
  refine ⟨p,hp,hl,?_,a*u,b*u,c*u+N*v,?_⟩
  · simpa [form,g] using he
  · rw [←ef]
    exact (cofactor_identity identity u v).symm

/-- Unlike a prime denominator, the prime here appears with exponent one in the target.
The targets are squarefree and have primitive representations automatically. -/
theorem squarefree_114_prime_cofactors (pv : TranslatedPrimeValues)
    (M : ℕ) (hm : M≠0) (r : ℤ) (hr : IsCoprime (M:ℤ) r) (L : ℕ) :
    ∃ p : ℕ, p.Prime ∧ L<p ∧ (p:ZMod M)=(r:ZMod M) ∧ Squarefree (114*p) ∧
      IsSumOfThreeCubes (114*(p:ℤ)) := by
  obtain ⟨s,hs,sr⟩ := PrimitiveCubicValues.unit_lift (N:=114*M) (mul_ne_zero (by decide) hm)
    (dvd_mul_left M 114) hr
  have ad : ¬((114:ℤ)*s≡4 [ZMOD 9] ∨ 114*s≡5 [ZMOD 9]) := by
    rintro (h|h) <;> simp [Int.ModEq] at h <;> omega
  obtain ⟨p,hp,hl,he,repr⟩ := positive_prime_cofactors pv 114 M (by decide) hm s
    (by exact_mod_cast hs) ad (max L 114)
  have hpN : ¬ p∣114 := by
    intro h
    have bound := Nat.le_of_dvd (by decide : 0<114) h
    omega
  have sf114 : Squarefree (114:ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 6 19)).2
      ⟨(Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).2
        ⟨Nat.prime_two.prime.squarefree,Nat.prime_three.prime.squarefree⟩,
        (by decide : Nat.Prime 19).prime.squarefree⟩
  have sf : Squarefree (114*p) := (Nat.squarefree_mul (hp.coprime_iff_not_dvd.2 hpN).symm).2
    ⟨sf114,hp.prime.squarefree⟩
  exact ⟨p,hp,by omega,he.trans ((ZMod.intCast_eq_intCast_iff ..).2 sr),sf,repr⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
/-- An explicit squarefree target in the family with cancellation by a factor of
more than thirty-two million. The primality check is performed by the kernel. -/
theorem cancellation_example : Nat.Prime 273091267 ∧
    (-987943:ℤ)^3 + (-363979)^3 + 1004144^3 = 114 * 273091267 ∧
    (1004144:ℤ)^3 > 32000000 * (114 * 273091267) := by
  constructor
  · norm_num1
  · constructor <;> norm_num1

#print axioms positive_prime_cofactors
#print axioms squarefree_114_prime_cofactors
#print axioms cancellation_example
end ThreeCubesResearch.PrimeCofactorTargets
