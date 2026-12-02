import TwoPolePrimeDeletion
import SquarefreePoleContent
import SquarefreeDenominatorProgressions

/-! An entire squarefree denominator in a fixed principal progression can be
removed on a rational chart with a repeated rational pole and one simple
rational pole. A single progression serves any finite collection of charts. -/
namespace ThreeCubesResearch.TwoPolePrincipalProgression
open Polynomial SumOfThreeCubes SquarefreeDenominatorProgressions

/-- After fixing u, the three numerators are integer polynomials in t.
The offset of the simple linear factor may depend on u. -/
structure Chart (n : ℤ) where
  b : ℤ
  c : ℤ
  R : ℤ
  bn : b≠0
  cn : c≠0
  rn : R≠0
  m : ℕ
  off : ℤ → ℤ
  numer : ℤ → Fin 3 → ℤ[X]
  onCurve : ∀ u v, ((numer u 0).eval v)^3+((numer u 1).eval v)^3+((numer u 2).eval v)^3 =
    n*(c*u^(m+2)*(off u+b*v))^3

/-- This includes every reduced denominator when R bounds the projective
content at primitive pairs. Allowing signed content handles either sign of
the displayed common denominator. -/
def Carries {n : ℤ} (A : Chart n) (D : ℕ) : Prop :=
  ∃ u t g : ℤ, g≠0 ∧ g∣A.R ∧ A.c*u^(A.m+2)*(A.off u+A.b*t)=g*(D:ℤ) ∧
    ∀ i, g∣(A.numer u i).eval t

def modulus {n : ℤ} (A : Chart n) : ℕ := (A.b*A.c*A.R).natAbs

theorem modulus_pos {n : ℤ} (A : Chart n) : 0 < modulus A :=
  Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero A.bn A.cn) A.rn)

theorem integral {n : ℤ} (A : Chart n) {D : ℕ} (square : Squarefree D)
    (progression : (A.b*A.c*A.R)∣(D:ℤ)-1) (occurs : Carries A D) : IsSumOfThreeCubes n := by
  obtain ⟨u,t,g,gn,cap,raw,common⟩ := occurs
  have square' : Squarefree ((D:ℤ).natAbs) := by simpa only [Int.natAbs_natCast] using square
  have ucap : u∣A.R := by
    apply (SquarefreePoleContent.int_divides_content square' _).trans cap
    rw [←raw]
    exact ⟨A.c*u^A.m*(A.off u+A.b*t),by rw [pow_add];ring⟩
  have cop : IsCoprime (D:ℤ) (A.b*A.c*A.R) := by
    simpa only [sub_add_cancel] using IsCoprime.add_one_left_of_dvd progression
  have c := cop.of_mul_right_left.of_mul_right_right
  have uc := cop.of_mul_right_right.of_isCoprime_of_dvd_right ucap
  have all : IsCoprime (D:ℤ) (A.c*u^(A.m+2)) := c.mul_right uc.pow_right
  have linear : (D:ℤ)∣A.off u+A.b*t := all.dvd_of_dvd_mul_left ⟨g,by rw [raw];ring⟩
  have step : A.b*g∣(D:ℤ)-1 := by
    apply (mul_dvd_mul_left A.b cap).trans
    apply Dvd.dvd.trans _ progression
    exact ⟨A.c,by ring⟩
  have dp : (D:ℤ)≠0 := by exact_mod_cast square.ne_zero
  obtain ⟨_,_,_,_,solution⟩ := TwoPolePrimeDeletion.remove_linear (A.numer u) n
    (A.c*u^(A.m+2)) (A.off u) A.b t D g 1 gn dp step linear (by simpa using raw) common (A.onCurve u)
  simpa using solution

theorem avoids_finite {n : ℤ} (ad : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (no : ¬IsSumOfThreeCubes n) {h : ℕ} (A : Fin h → Chart n) :
    ∃ M : ℕ, 0<M ∧ ∀ L : ℕ, ∃ D : ℕ, L<D ∧ Squarefree D ∧
      (D:ZMod M)=1 ∧ (∃ W : CubicPath.Point ℤ, W 3=(D:ℤ) ∧ CubicPath.On n W ∧
        ∃ i : Fin 3, IsCoprime (D:ℤ) (W i.castSucc)) ∧
      (∀ p : ℕ, p.Prime → p∣D → L<p) ∧ ∀ j, ¬Carries (A j) D := by
  classical
  let M := ∏ i, modulus (A i)
  have mp : 0<M := Finset.prod_pos fun i _ => modulus_pos (A i)
  refine ⟨M,mp,?_⟩
  intro L
  obtain ⟨D,W,dl,sq,res,den,on,red,rough⟩ :=
    every_unit_class (r:=1) ad mp.ne' isCoprime_one_right L
  have one : (D:ZMod M)=1 := by simpa only [Int.cast_one] using res
  refine ⟨D,dl,sq,one,⟨W,den,on,red⟩,fun p pp dv => (rough p pp dv).1,?_⟩
  intro j occ
  apply no (integral (A j) sq ?_ occ)
  have diff : (((D:ℤ)-1:ℤ):ZMod M)=0 := by simp only [Int.cast_sub,Int.cast_natCast,Int.cast_one,one,sub_self]
  have md := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp diff
  have dd : modulus (A j)∣M := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have whole : ((modulus (A j):ℕ):ℤ)∣(D:ℤ)-1 :=
    (show ((modulus (A j):ℕ):ℤ)∣(M:ℤ) by exact_mod_cast dd).trans md
  exact Int.natAbs_dvd.mp whole

#print axioms integral
#print axioms avoids_finite
end ThreeCubesResearch.TwoPolePrincipalProgression
