import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

/-! The square cover for integer pair sums near z = -3(x+y). -/
namespace ThreeCubesResearch.AngularCubicCofactors
open Polynomial

def sextic {R : Type*} [CommRing R] (a n x : R) : R :=
  321*(x^3-n)^2-324*a*x*(x^3-n)+108*a^2*x^2-12*a^3

def slope {R : Type*} [CommRing R] (a n x : R) : R :=
  1926*x^2*(x^3-n)-324*a*(4*x^3-n)+216*a^2*x

/-- The formal derivative of the displayed sextic. -/
theorem derivative_eq {R : Type*} [CommRing R] (a n : R) :
    derivative (sextic (C a) (C n) X) = slope (C a) (C n) X := by
  simp [sextic,slope,derivative_pow,derivative_mul]
  simp only [C_ofNat]; ring

/-- A bounded-offset pair-sum candidate has a point on an explicit shifted sextic. -/
theorem square_cover {x z d r a n j : ℤ} (hd : d≠0)
    (center : r=z+3*d) (cofactor : r^3-n=a*d)
    (hit : x^3+(d-x)^3+z^3=n+j*d) :
    (3*a*(2*x-d))^2=sextic a n r+12*a^2*j := by
  have h : d*(3*(2*x-d)^2-(107*d^2-108*r*d+36*r^2-4*a+4*j))=0 := by
    rw [center] at *
    linear_combination 4*hit - 4*cofactor
  have w := (mul_eq_zero.mp h).resolve_left hd
  unfold sextic; rw [cofactor]
  linear_combination 3*a^2*w

private def exceptional {R : Type*} [CommRing R] (x : R) : R :=
  16*x^3-12016504*x^2+1407424737889*x-15696358354872

private lemma no_exceptional (x : ℚ) : exceptional x ≠ 0 := by
  intro h
  let P : ℤ[X] := X^3-C 12016504*X^2+C (16*1407424737889)*X-C (16^2*15696358354872)
  have mon : P.Monic := by dsimp [P]; monicity!
  have root : aeval (16*x) P=0 := by
    simp only [P,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C]
    norm_num; unfold exceptional at h; linear_combination 256*h
  obtain ⟨z,hz,_⟩ := exists_integer_of_is_root_of_monic mon root
  change 16*x=(z:ℚ) at hz
  have ie : z^3-12016504*z^2+(16*1407424737889)*z-16^2*15696358354872=0 := by
    apply Int.cast_injective (α:=ℚ); push_cast; rw [←hz]
    unfold exceptional at h; linear_combination 256*h
  have localTest : ∀ y : ZMod 5,
      y^3-12016504*y^2+(16*1407424737889)*y-16^2*15696358354872≠0 := by decide
  apply localTest (z:ZMod 5)
  have hmod := congrArg (fun k : ℤ => (k:ZMod 5)) ie
  push_cast at hmod
  linear_combination hmod

private def bezoutSextic {R : Type*} [CommRing R] (a n x : R) : R :=
  -96*a^8 -
    124992*a^7*x^2 -
    68496624*a^6*n*x +
    277344*a^6*x^4 -
    30365304*a^5*n^2 +
    169182408*a^5*n*x^3 -
    17838317376*a^4*n^2*x^2 +
    1401246596916*a^3*n^3*x +
    82592419176*a^3*n^2*x^4 -
    6301516868712*a^2*n^4 +
    4248796646946*a^2*n^3*x^3 +
    23775012222156*a*n^4*x^2 -
    43064367794136*n^4*x^4

private def bezoutSlope {R : Type*} [CommRing R] (a n x : R) : R :=
  -6896*a^8*x -
    3794880*a^7*n +
    36384*a^7*x^3 +
    20949192*a^6*n*x^2 -
    46224*a^6*x^5 -
    938165760*a^5*n^2*x -
    28197068*a^5*n*x^4 +
    79401623352*a^4*n^3 +
    7604403504*a^4*n^2*x^3 +
    18474582978*a^3*n^3*x^2 -
    13765403196*a^3*n^2*x^5 +
    3076518206735*a^2*n^4*x -
    708132774491*a^2*n^3*x^4 +
    2755089855882*a*n^5 -
    6377326399314*a*n^4*x^3 -
    7177394632356*n^5*x^2 +
    7177394632356*n^4*x^5


private theorem bezout {R : Type*} [CommRing R] (a n x : R) :
    bezoutSextic a n x * sextic a n x + bezoutSlope a n x * slope a n x =
    72*a^2*(16*a^9-12016504*a^6*n^2+1407424737889*a^3*n^4-15696358354872*n^6) := by
  unfold bezoutSextic sextic bezoutSlope slope; ring

/-- At every nonzero rational cofactor and level the sextic has no multiple root
even over extensions of the rationals. -/
theorem no_multiple_root {a n : ℚ} (ha : a≠0) (hn : n≠0) {K : Type*} [Field K] [CharZero K]
    (x : K) (hx : sextic (a:K) (n:K) x=0) : slope (a:K) (n:K) x≠0 := by
  intro hd
  have h := bezout (a:K) (n:K) x
  rw [hx,hd,mul_zero,mul_zero,add_zero] at h
  have hq : 0=72*a^2*(16*a^9-12016504*a^6*n^2+1407424737889*a^3*n^4-15696358354872*n^6) := by
    exact_mod_cast h
  have he := (mul_eq_zero.mp hq.symm).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
  apply no_exceptional (a^3/n^2)
  unfold exceptional; field_simp; linear_combination he

private def pell : ℕ → ℤ × ℤ
  | 0 => (3,15)
  | i+1 =>
    let (d,w) := pell i
    (215*d+36*w-108,1284*d+215*w-648)

private lemma pell_control (i : ℕ) :
    let (d,w) := pell i
    3*w^2-107*d^2+108*d-36=0 ∧ d%2=w%2 ∧ (i:ℤ)+3≤d ∧ 15≤w := by
  induction i with
  | zero => decide
  | succ i ih =>
    cases h : pell i with
    | mk d w =>
      rw [h] at ih
      obtain ⟨eq,hp,hd,hw⟩ := ih
      simp only [pell,h,Nat.cast_succ]
      refine ⟨?_,by omega,by omega,by omega⟩
      linear_combination eq

/-- Sharpness of the noncube hypothesis: at target one unbounded integer triples
stay exactly on z+3(x+y)=1. Scaling gives the corresponding result for every nonzero cube. -/
theorem cube_one_exception (H : ℕ) :
    ∃ x y z : ℤ, x^3+y^3+z^3=1 ∧ z+3*(x+y)=1 ∧ (H:ℤ)≤x+y := by
  have h := pell_control H
  obtain ⟨d,w,hp⟩ : ∃ d w : ℤ, pell H=(d,w) := ⟨_,_,rfl⟩
  rw [hp] at h
  obtain ⟨eq, parity, height, _⟩ := h
  let x := (d+w)/2
  have hx : 2*x=d+w := by dsimp [x]; omega
  refine ⟨x,d-x,1-3*d,?_,by ring,by omega⟩
  have he : 3*(2*x-d)^2-107*d^2+108*d-36=0 := by
    rw [show 2*x-d=w by omega]; exact eq
  have h4 : 4*(x^3+(d-x)^3+(1-3*d)^3-1)=0 := by
    linear_combination d*he
  omega

#print axioms derivative_eq
#print axioms square_cover
#print axioms no_multiple_root
#print axioms cube_one_exception

end ThreeCubesResearch.AngularCubicCofactors
