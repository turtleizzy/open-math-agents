import RamifiedCancellation
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Changing the sign of the unique integral coordinate of a primitive input.
The new pair sum is free. A repeated tangent construction produces integral
simultaneous representations that stay on the opposite-residue branch. -/

namespace ThreeCubesResearch.RamifiedSignReversal
open RamifiedCancellation

structure Point where
  u : ℤ
  d : ℤ
  w : ℤ
  x : ℤ
  y : ℤ

def form (p : Point) : ℤ :=
  2*p.w^3+p.d*(p.u^2-3*p.d*p.u+9*p.d^2)-p.x^3-p.y^3

def blend (p : Point) (i k l m r q : ℤ) : Point :=
  ⟨r*p.u-q*i,r*p.d,r*p.w-q*k,r*p.x-q*l,r*p.y-q*m⟩

def quad (p : Point) (i k l m : ℤ) : ℤ := 6*p.w*k^2+p.d*i^2-3*p.x*l^2-3*p.y*m^2

def lin (p : Point) (i k l m : ℤ) : ℤ :=
  6*p.w^2*k+p.d*(2*p.u-3*p.d)*i-3*p.x^2*l-3*p.y^2*m

def cub (k l m : ℤ) : ℤ := 2*k^3-l^3-m^3

def step (p : Point) (s t : ℤ) : Point :=
  let k := p.d*(2*p.u-3*p.d)
  let i := 3*(p.x^2*(3*s)+p.y^2*(3*t)-2*p.w^2)
  let l := k*(3*s)
  let m := k*(3*t)
  blend p i k l m (cub k l m) (quad p i k l m)

/-- Polarization of the cubic gives its third point on a tangent line. -/
theorem on_step {p : Point} (zero : form p=0) (s t : ℤ) : form (step p s t)=0 := by
  have id (i k l m r q : ℤ) : form (blend p i k l m r q)=
      r^3*form p-r^2*q*lin p i k l m+r*q^2*quad p i k l m-q^3*cub k l m := by
    unfold form blend lin quad cub; dsimp; ring
  unfold step; dsimp only
  rw [id,zero]
  have tangent : lin p (3*(p.x^2*(3*s)+p.y^2*(3*t)-2*p.w^2))
      (p.d*(2*p.u-3*p.d)) (p.d*(2*p.u-3*p.d)*(3*s)) (p.d*(2*p.u-3*p.d)*(3*t))=0 := by
    unfold lin; ring
  rw [tangent]; ring

def stays (p : Point) : Prop := (p.u:ZMod 3)=1 ∧ (p.d:ZMod 3)=1 ∧
  (p.w:ZMod 3)=2 ∧ (p.x:ZMod 3)=1 ∧ (p.y:ZMod 3)=1

/-- The tangent formulas are integral and preserve the signs at 3. -/
theorem stays_step {p : Point} (h : stays p) (s t : ℤ) : stays (step p s t) := by
  obtain ⟨hu,hd,hw,hx,hy⟩ := h
  unfold stays step blend cub quad; dsimp
  push_cast
  simp only [hu,hd,hw,hx,hy,show (3:ZMod 3)=0 by decide]
  norm_num; decide

def seed : Point := ⟨-5,1,2,1,4⟩

def family (a b c : ℤ) : Point := step (step seed a 0) b c

private theorem cube_mod (z : ℤ) (h : (z:ZMod 3)=1) : z^3≡1 [ZMOD 9] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.1 ((ZMod.intCast_eq_intCast_iff z 1 3).1 h)
  have ez : z=1-3*k := by omega
  apply Int.modEq_iff_dvd.2
  exact ⟨k-3*k^2+3*k^3,by rw [ez]; ring⟩

theorem witnesses {p : Point} (zero : form p=0) (h : stays p) :
    let n := core p.u p.d p.w
    n≡3 [ZMOD 9] ∧ ¬3∣p.u+3*p.d ∧ p.w≡2 [ZMOD 3] ∧
    27*n=(p.u+3*p.d)^3+(6*p.d-p.u)^3+(3*p.w)^3 ∧ n=p.x^3+p.y^3+(-p.w)^3 := by
  obtain ⟨hu,hd,hw,hx,hy⟩ := h
  have z : ((-p.w:ℤ):ZMod 3)=1 := by push_cast; rw [hw]; decide
  have rep : core p.u p.d p.w=p.x^3+p.y^3+(-p.w)^3 := by
    unfold core; unfold form at zero; linear_combination zero
  have nn := ((cube_mod _ hx).add (cube_mod _ hy)).add (cube_mod _ z)
  have units : ¬3∣p.u+3*p.d := by
    intro e
    have v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 e
    push_cast at v
    simp [hu,show (3:ZMod 3)=0 by decide] at v
  exact ⟨rep ▸ nn,units,(ZMod.intCast_eq_intCast_iff _ 2 3).1 hw,
    (norm_identity p.u p.d p.w).symm,rep⟩

/-- Every parameter choice gives an integral cancellation witness for a target
congruent to 3 modulo 9 with the old coordinate in the opposite class. -/
theorem family_witnesses (a b c : ℤ) :
    let p := family a b c
    let n := core p.u p.d p.w
    n≡3 [ZMOD 9] ∧ ¬3∣p.u+3*p.d ∧ p.w≡2 [ZMOD 3] ∧
    27*n=(p.u+3*p.d)^3+(6*p.d-p.u)^3+(3*p.w)^3 ∧ n=p.x^3+p.y^3+(-p.w)^3 := by
  exact witnesses (on_step (on_step (p:=seed) (by decide) _ _) _ _)
    (stays_step (stays_step (p:=seed) (by unfold stays seed; decide +kernel) _ _) _ _)

/-- The new pair sum and difference give a finite divisor test for each
prescribed sign reversal with nonzero residual. -/
theorem divisor_criterion (n w : ℤ) (nonzero : n+w^3≠0) :
    (∃ x y : ℤ, n=x^3+y^3+(-w)^3) ↔
    ∃ s h v : ℤ, s≠0 ∧ s*h=n+w^3 ∧ s^2+3*v^2=4*h ∧ s≡v [ZMOD 2] := by
  constructor
  · rintro ⟨x,y,e⟩
    refine ⟨x+y,x^2-x*y+y^2,x-y,?_,?_,by ring,(show (x+y)%2=(x-y)%2 by omega)⟩
    · intro hz; apply nonzero; rw [show y= -x by omega] at e; linear_combination e
    · linear_combination -e
  · rintro ⟨s,h,v,_,prod,square,parity⟩
    let x := (s+v)/2
    let y := s-x
    have xx : 2*x=s+v := by change s%2=v%2 at parity; dsimp [x]; omega
    refine ⟨x,y,?_⟩
    have r : 4*(n-(x^3+y^3+(-w)^3))=0 := by
      dsimp only [y]
      linear_combination -4*prod - s*square -3*s*(2*x-s+v)*xx
    linarith only [r]

private theorem inert_divides_sum {p : ℕ} (prime : p.Prime) (inert : p%3=2)
    (x y : ℤ) (div : (p:ℤ)∣x^3+y^3) : (p:ℤ)∣x+y := by
  let : Fact p.Prime := ⟨prime⟩
  have inv (a : ZMod p) : (a^3)^((2*p-1)/3)=a := by
    by_cases zero : a=0
    · simp [zero,show (2*p-1)/3≠0 by omega]
    rw [←pow_mul,show 3*((2*p-1)/3)=(p-1)*2+1 by omega,pow_succ,pow_mul,
      ZMod.pow_card_sub_one_eq_one zero]; ring
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 div
  push_cast at e
  have eqc : (x:ZMod p)^3=(-(y:ZMod p))^3 := by linear_combination e
  have xy : (x:ZMod p)=-(y:ZMod p) := by rw [←inv x,eqc,inv]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
  push_cast; rw [xy]; ring

/-- For a positive sum of two cubes, each inert prime divisor is bounded
by the actual pair sum, which is at most the real cube root of four times
the sum of cubes. -/
theorem inert_bound {p : ℕ} (prime : p.Prime) (inert : p%3=2)
    (x y : ℤ) (positive : 0<x^3+y^3) (div : (p:ℤ)∣x^3+y^3) :
    (p:ℤ)^3≤4*(x^3+y^3) := by
  have id : 4*(x^3+y^3)=(x+y)*((x+y)^2+3*(x-y)^2) := by ring
  have st : 0<x+y := by
    by_contra! h
    have r := mul_nonpos_of_nonpos_of_nonneg h (show 0≤(x+y)^2+3*(x-y)^2 by positivity)
    linarith only [r,id,positive]
  have lower := Int.le_of_dvd st (inert_divides_sum prime inert x y div)
  calc
    (p:ℤ)^3 ≤ (x+y)^3 := pow_le_pow_left₀ (by positivity) lower _
    _ ≤ 4*(x^3+y^3) := by nlinarith [mul_nonneg st.le (sq_nonneg (x-y))]

def oldU (j : ℤ) := 45*j+44
def oldW (j : ℤ) := -9*j-10

/-- A free pair sum cannot sign-reverse these particular primitive inputs.
This obstruction concerns `−w` only. -/
theorem failed_reversal {p : ℕ} (prime : p.Prime) (j : ℤ) (progression : (p:ℤ)=18*j+17) :
    let u := oldU j
    let w := oldW j
    let n := core u 1 w
    n≡3 [ZMOD 9] ∧ ¬3∣u+3 ∧ w≡2 [ZMOD 3] ∧ 27*n=(u+3)^3+(6-u)^3+(3*w)^3 ∧
      ¬∃ x y : ℤ, n=x^3+y^3+(-w)^3 := by
  let u := oldU j
  let w := oldW j
  let n := core u 1 w
  change n≡3 [ZMOD 9] ∧ ¬3∣u+3 ∧ w≡2 [ZMOD 3] ∧ _ ∧ _
  have ur : (u:ZMod 9)=8 := (ZMod.intCast_eq_intCast_iff _ 8 9).2 (show u%9=8 by dsimp [u,oldU]; omega)
  have wr : (w:ZMod 9)=8 := (ZMod.intCast_eq_intCast_iff _ 8 9).2 (show w%9=8 by dsimp [w,oldW]; omega)
  have nr : (n:ZMod 9)=3 := by dsimp [n,core]; push_cast; rw [ur,wr]; decide
  refine ⟨(ZMod.intCast_eq_intCast_iff _ 3 9).1 nr,by dsimp [u,oldU]; omega,
    (show w%3=2 by dsimp [w,oldW]; omega),by simpa [n,u,w,core] using (norm_identity (oldU j) 1 (oldW j)).symm,?_⟩
  rintro ⟨x,y,e⟩
  have inert : p%3=2 := by omega
  have lp : 17≤(p:ℤ) := by omega
  have qp : 0<(p:ℤ) := by omega
  have f : 4*((-x)^3+(-y)^3)=(p:ℤ)*(p^2-16*p+27) := by
    rw [progression]; dsimp [n,u,w,oldU,oldW,core] at e; linear_combination 4*e
  have mpos : 0<(p:ℤ)*(p^2-16*p+27) := by
    apply mul_pos qp
    nlinarith [mul_nonneg qp.le (show 0≤(p:ℤ)-16 by omega)]
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using prime)
  have dvd4 : (p:ℤ)∣4*((-x)^3+(-y)^3) := ⟨_,f⟩
  have four : ¬(p:ℤ)∣4 := fun e => (show ¬(p:ℤ)≤4 by omega) (Int.le_of_dvd (by decide) e)
  have dv := (pp.dvd_mul.mp dvd4).resolve_left four
  have lb := inert_bound prime inert (-x) (-y) (by linarith only [f,mpos]) dv
  rw [f] at lb
  nlinarith [mul_pos qp (show 0<16*(p:ℤ)-27 by omega)]

/-- These failed inputs occur for arbitrarily large inert primes. -/
theorem unbounded_failed_inputs (N : ℕ) : ∃ p : ℕ, N<p ∧ p.Prime ∧ ∃ j : ℤ,
    (p:ℤ)=18*j+17 ∧ ¬∃ x y : ℤ, core (oldU j) 1 (oldW j)=x^3+y^3+(-(oldW j))^3 := by
  obtain ⟨p,gt,hp,con⟩ := Nat.forall_exists_prime_gt_and_modEq N (q:=18) (a:=17) (by decide) (by decide)
  have m : p%18=17 := con
  let j : ℤ := p/18
  have pj : (p:ℤ)=18*j+17 := by dsimp [j]; omega
  exact ⟨p,gt,hp,j,pj,(failed_reversal hp j pj).2.2.2.2⟩

end ThreeCubesResearch.RamifiedSignReversal
