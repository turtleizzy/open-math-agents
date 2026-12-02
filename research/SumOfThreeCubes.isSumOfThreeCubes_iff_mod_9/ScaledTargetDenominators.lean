import PositiveSquarefreeClass
import PrescribedPrimeFactorChart
import UniformAllTargets
import UniformFirstBaseFree
import UniformLocalCenterCriterion

/-! Exact common denominators with an arbitrary prescribed integer factor.
Apply a primitive tangent pencil to the scaled target. Its endpoint avoids
the vertex modulo every prescribed denominator prime, including three.
The squarefree cofactor theorem has no analytic hypothesis. -/
namespace ThreeCubesResearch.ScaledTargetDenominators
open CubicPath TangentPencil PrimeDenominatorForms UniformPrimeProgressions
open PrimeDenominatorClasses

def Result (kind : ℕ → Prop) (n : ℤ) (D M : ℕ) (r : ℤ) (L : ℕ) : Prop :=
  ∃ (q : ℕ) (X : Fin 3 → ℤ), L<q ∧ kind q ∧ (q:ZMod M)=r ∧ D.Coprime q ∧
    (∀p : ℕ, p.Prime → p∣q → L<p) ∧
    X 0^3+X 1^3+X 2^3=n*((D*q:ℕ):ℤ)^3 ∧
    ∀p : ℕ, p.Prime → p∣D*q → ∃i : Fin 3, ¬(p:ℤ)∣X i

def Source (kind : ℕ → Prop) : Prop :=
  ∀ a b c d : ℤ, a≠0 → IsCoprime a d → Irreducible (polynomial a b c d) →
  ∀N : ℕ, 0<N → IsCoprime (N:ℤ) a → ∀K : ℕ,
    ∃ (q : ℕ) (u v : ℤ), K<q ∧ kind q ∧ (u:ZMod N)=1 ∧ (v:ZMod N)=0 ∧
      IsCoprime u v ∧ form a b c d u v=q ∧ ∀p : ℕ, p.Prime → p∣q → K<p

private theorem square_source : Source Squarefree := by
  intro a b c d an cop irr N pos unit K
  obtain ⟨u,v,uc,vc,prim,big,sq,avoid⟩ := PositiveSquarefreeClass.in_class
    an cop irr N pos 1 0 (by simpa [form] using unit) K
  let w := form a b c d u v
  have wn : (w.natAbs:ℤ)=w := (Int.natCast_natAbs w).trans (abs_of_pos (by dsimp [w];omega))
  have large : K<w.natAbs := by exact_mod_cast (show (K:ℤ)<w.natAbs by rwa [wn])
  refine ⟨w.natAbs,u,v,large,sq,by simpa using uc,by simpa using vc,prim,wn.symm,?_⟩
  intro p hp dv
  by_contra! small
  exact avoid p hp small (Int.natCast_dvd.mpr dv)

private theorem prime_source (pv : TranslatedPrimeValues) : Source Nat.Prime := by
  intro a b c d an cop irr N pos unit K
  obtain ⟨p,x,y,hp,big,raw⟩ := PrescribedPrimeFactorChart.translated_unit
    pv an cop irr N pos 1 0 (by simpa [form] using unit) K
  refine ⟨p,1+N*x,0+N*y,big,hp,by simp,by simp,CubicCancellation.prime_parameters hp raw,raw,?_⟩
  intro l hl dv
  exact ((Nat.prime_dvd_prime_iff_eq hl hp).mp dv) ▸ big

private theorem restrict {a b : ℤ} {p N : ℕ} (dvd : p∣N) (eqn : (a:ZMod N)=b) :
    (a:ZMod p)=b := (ZMod.intCast_eq_intCast_iff ..).mpr
      (((ZMod.intCast_eq_intCast_iff ..).mp eqn).of_dvd (by exact_mod_cast dvd))

theorem construct (kind : ℕ → Prop) (source : Source kind)
    (primeKind : ∀p : ℕ, p.Prime → kind p) (n : ℤ) (D M : ℕ) (dp : 0<D) (mp : 0<M)
    (r : ℤ) (unit : IsCoprime (M:ℤ) r)
    (ad : ¬(n*(D:ℤ)^3≡4 [ZMOD 9] ∨ n*(D:ℤ)^3≡5 [ZMOD 9])) (L : ℕ) :
    Result kind n D M r L := by
  let N := D*M
  have Npos : 0<N := Nat.mul_pos dp mp
  have mN : M∣N := dvd_mul_left M D
  obtain ⟨e,eu,er⟩ := PrimitiveCubicValues.unit_lift (N:=6*N) (by positivity)
    (mN.trans (dvd_mul_left N 6)) unit
  push_cast at eu
  have euN : IsCoprime (N:ℤ) e := eu.of_mul_left_right
  have er' : (e:ZMod M)=r := (ZMod.intCast_eq_intCast_iff ..).mpr er
  let t := n*(D:ℤ)^3
  by_cases zero : n=0
  · subst n
    let : NeZero N := ⟨Npos.ne'⟩
    obtain ⟨p,pl,hp,pr⟩ := Nat.forall_exists_prime_gt_and_eq_mod
      ((ZMod.coe_int_isUnit_iff_isCoprime ..).mpr euN) (max L D)
    have pc : p.Coprime D := hp.coprime_iff_not_dvd.mpr (fun div =>
      (not_le_of_gt ((le_max_right ..).trans_lt pl)) (Nat.le_of_dvd dp div))
    have pM := restrict (a:=(p:ℤ)) mN (by simpa using pr : ((p:ℤ):ZMod N)=e)
    refine ⟨p,![1,-1,0],(le_max_left ..).trans_lt pl,primeKind p hp,?_,pc.symm,?_,?_,?_⟩
    · simpa using pM.trans er'
    · intro l hl div
      exact ((Nat.prime_dvd_prime_iff_eq hl hp).mp div) ▸ (le_max_left ..).trans_lt pl
    · simp
    · intro l hl _
      exact ⟨0,fun div => (Nat.prime_iff_prime_int.mp hl).not_isUnit (isUnit_of_dvd_one div)⟩
  have tn : t≠0 := mul_ne_zero zero (pow_ne_zero _ (by exact_mod_cast dp.ne'))
  have center := centers_of_base UniformProjection.first_base_free t tn ad N Npos.ne' e eu
  obtain ⟨A,pencil,avoid⟩ := cone_pencil_from_local_center (r:=e) Npos.ne' eu rfl center
  obtain ⟨B,C,E,i,R,an,ac,irr,on,classA,rn,bound⟩ := pencil
  have unitA : IsCoprime (N:ℤ) (A 3) := (ZMod.coe_int_isUnit_iff_isCoprime ..).mp
    (classA ▸ (ZMod.coe_int_isUnit_iff_isCoprime ..).mpr euN)
  let K := max L (max D R.natAbs)
  obtain ⟨q,u,v,large,typeq,uc,vc,prim,raw,rough⟩ := source _ _ _ _ an ac irr N Npos unitA K
  let W := atBinary A B C E u v
  have wd : W 3=(q:ℤ) := raw
  have endpoint (j : Fin 4) : ((W j:ℤ):ZMod N)=A j := by
    simp [W,atBinary,uc,vc]
  have qcl : (q:ZMod N)=e := by simpa only [wd,Int.cast_natCast] using (endpoint 3).trans classA
  have largeD : D≤K := (le_max_left ..).trans (le_max_right ..)
  have largeR : R.natAbs≤K := (le_max_right ..).trans (le_max_right ..)
  have cop : D.Coprime q := Nat.coprime_of_dvd (fun p hp hD hq =>
    (not_le_of_gt (rough p hp hq)) ((Nat.le_of_dvd dp hD).trans largeD))
  refine ⟨q,fun j => W j.castSucc,(le_max_left ..).trans_lt large,typeq,?_,cop,?_,?_,?_⟩
  · have out := restrict (a:=(q:ℤ)) mN (by simpa using qcl : ((q:ℤ):ZMod N)=e)
    simpa using out.trans er'
  · exact fun p hp hq => (le_max_left ..).trans_lt (rough p hp hq)
  · have eqn := on u v
    change W 0^3+W 1^3+W 2^3=t*(W 3)^3 at eqn
    rw [wd] at eqn
    change W 0^3+W 1^3+W 2^3=_
    rw [eqn]
    simp [t,mul_pow,mul_assoc]
  · intro p hp dv
    rcases hp.dvd_mul.mp dv with pd|pq
    · have pn : p∣N := pd.trans (dvd_mul_right D M)
      have p3 : (p:ℤ)^3∣t := dvd_mul_of_dvd_right
        (pow_dvd_pow_of_dvd (show (p:ℤ)∣(D:ℤ) by exact_mod_cast pd) 3) n
      have a3 : ¬(p:ℤ)∣A 3 := fun bad => (Nat.prime_iff_prime_int.mp hp).not_isUnit
        (unitA.isUnit_of_dvd' (by exact_mod_cast pn) bad)
      obtain ⟨j,good⟩ := avoid p hp p3 a3
      refine ⟨j,fun bad => good ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_)⟩
      exact (restrict pn (endpoint j.castSucc)).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr bad)
    · refine ⟨i,fun bad => ?_⟩
      have pw : (p:ℤ)∣W 3 := by rw [wd];exact_mod_cast pq
      have dR := bound u v p prim pw bad
      exact (not_le_of_gt (rough p hp pq)) ((Nat.le_of_dvd (Int.natAbs_pos.mpr rn)
        (Int.natCast_dvd.mp dR)).trans largeR)

theorem squarefree (n : ℤ) (D M : ℕ) (dp : 0<D) (mp : 0<M) (r : ℤ)
    (unit : IsCoprime (M:ℤ) r) (ad : ¬(n*(D:ℤ)^3≡4 [ZMOD 9] ∨ n*(D:ℤ)^3≡5 [ZMOD 9]))
    (L : ℕ) : Result Squarefree n D M r L :=
  construct Squarefree square_source (fun _ hp => hp.squarefree) n D M dp mp r unit ad L

theorem prime (pv : TranslatedPrimeValues) (n : ℤ) (D M : ℕ) (dp : 0<D) (mp : 0<M) (r : ℤ)
    (unit : IsCoprime (M:ℤ) r) (ad : ¬(n*(D:ℤ)^3≡4 [ZMOD 9] ∨ n*(D:ℤ)^3≡5 [ZMOD 9]))
    (L : ℕ) : Result Nat.Prime n D M r L :=
  construct Nat.Prime (prime_source pv) (fun _ hp => hp) n D M dp mp r unit ad L

#print axioms squarefree
#print axioms prime
end ThreeCubesResearch.ScaledTargetDenominators
