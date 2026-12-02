import RamifiedPell
import Mathlib.NumberTheory.Pell
import Mathlib.Algebra.Polynomial.Roots

/-! Integral cancellations from two independent Pell recurrences on the affine
input plane with d=1. The shift is chosen by recovering a parameter from u. -/

namespace ThreeCubesResearch.RamifiedMixedSelector
open RamifiedCancellation

def D (u : ℤ) := u^2-3*u+9
def A (t : ℤ) := t+5
def G (t : ℤ) := -7*(t+4)

/-- A single integer square tests the prescribed mixed selector and recovers
the other two output coordinates, without a search for decompositions. -/
theorem prescribed_pair (b w a g : ℤ) :
    (∃ x y : ℤ, x+y=a ∧ w^3+b=x^3+y^3+(w+g)^3) ↔
    ∃ v : ℤ, v≡a [ZMOD 2] ∧ 3*a*v^2+3*g*(2*w+g)^2=4*b-a^3-g^3 := by
  constructor
  · rintro ⟨x,y,sum,rep⟩
    refine ⟨x-y,(show (x-y)%2=a%2 by omega),?_⟩
    rw [←sum]; linear_combination -4*rep
  · rintro ⟨v,parity,eq⟩
    let x := (a+v)/2
    have xval : 2*x=a+v := by change v%2=a%2 at parity; dsimp [x]; omega
    refine ⟨x,a-x,by ring,?_⟩
    have e : 4*(w^3+b-(x^3+(a-x)^3+(w+g)^3))=0 := by
      linear_combination -eq - 3*a*(2*x-a+v)*xval
    linarith only [e]

/-- On the first Pell conic, the mixed shift `−7(t+4)` is computable from
`u` via one positive square root and the linear congruence for `t`. -/
theorem recover_parameter (t u : ℤ) : D u=528*t^2+2016*t+247 ↔
    (264*t+504)^2=33*(2*u-3)^2+222303 := by
  unfold D; constructor
  · intro h; linear_combination -132*h
  · intro h; have e : 132*((u^2-3*u+9)-(528*t^2+2016*t+247))=0 := by linear_combination -h
    linarith only [e]

/-- A positive norm-one unit whose multiplication preserves both coordinates
modulo 6. Rescale the generalized Pell discriminant, then square the unit. -/
theorem unit_mod_six {d : ℤ} (pos : 0<d) (mod3 : d≡2 [ZMOD 3]) :
    ∃ p q : ℤ, 1<p ∧ 0<q ∧ p^2-d*q^2=1 ∧ p≡1 [ZMOD 6] ∧ q≡0 [ZMOD 6] := by
  have m : 36*d≡18 [ZMOD 27] := by change d%3=2 at mod3; change (36*d)%27=18; omega
  have ns : ¬IsSquare (36*d) := by
    rintro ⟨r,hr⟩
    have rr := (ZMod.intCast_eq_intCast_iff (36*d) 18 27).2 m
    rw [hr,Int.cast_mul] at rr
    exact (show ∀ x : ZMod 27, x*x≠18 by decide +kernel) r rr
  obtain ⟨e,ex,ey⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (show 0<36*d by positivity) ns
  have he := e.prop
  refine ⟨1+72*d*e.y^2,12*e.x*e.y,by nlinarith [mul_pos pos (sq_pos_of_pos ey)],by positivity,?_,?_,?_⟩
  · linear_combination -144*d*e.y^2*he
  · exact Int.modEq_iff_dvd.2 ⟨-12*d*e.y^2,by ring⟩
  · exact Int.modEq_iff_dvd.2 ⟨-2*e.x*e.y,by ring⟩

def turn (a g p q : ℤ) (v : ℤ×ℤ) : ℤ×ℤ := (p*v.1-g*q*v.2,a*q*v.1+p*v.2)

def second (t p q : ℤ) : ℕ → ℤ×ℤ
  | 0 => (39+17*t,5*t)
  | k+1 => turn (A t) (G t) p q (second t p q k)

/-- The indefinite binary norm remains fixed when the second parameter moves. -/
theorem turn_norm (a g p q : ℤ) (v : ℤ×ℤ) (unit : p^2-(-a*g)*q^2=1) :
    let y := turn a g p q v;
    a*y.1^2+g*y.2^2=a*v.1^2+g*v.2^2 := by
  unfold turn; dsimp; linear_combination (a*v.1^2+g*v.2^2)*unit

private theorem second_props (t p q : ℤ) (tpos : 0≤t) (pp : 1<p) (qp : 0<q)
    (unit : p^2-(-(A t)*G t)*q^2=1) (p6 : p≡1 [ZMOD 6]) (q6 : q≡0 [ZMOD 6]) (k : ℕ) :
    let y := second t p q k;
    0<y.1 ∧ (k:ℤ)≤y.2 ∧ y.1≡39+17*t [ZMOD 6] ∧ y.2≡5*t [ZMOD 6] ∧
    A t*y.1^2+G t*y.2^2=A t*(39+17*t)^2+G t*(5*t)^2 := by
  induction k with
  | zero => exact ⟨by dsimp [second]; omega,by dsimp [second]; omega,Int.ModEq.refl _,Int.ModEq.refl _,rfl⟩
  | succ k ih =>
    obtain ⟨vx,rx,v6,r6,nm⟩ := ih
    let y := second t p q k
    change 0 < p*y.1-G t*q*y.2 ∧ ↑(k+1) ≤ A t*q*y.1+p*y.2 ∧ _ ∧ _ ∧ _
    have yp : 0<y.1 := vx
    have rp : 0≤y.2 := (Int.natCast_nonneg k).trans rx
    have ap : 0<A t := by unfold A; omega
    have gp : 0< -G t := by unfold G; omega
    refine ⟨by nlinarith [mul_pos (show 0<p by omega) yp,mul_nonneg (mul_pos gp qp).le rp],?_,?_,?_,?_⟩
    · have hh := mul_pos (mul_pos ap qp) yp
      have mm := mul_nonneg (show 0≤p-1 by omega) rp
      change (k:ℤ)≤y.2 at rx; push_cast; nlinarith only [hh,mm,rx]
    · have h1 := p6.mul v6
      have h2 := ((q6.mul_left (G t)).mul r6)
      simpa [second,turn] using h1.sub h2
    · have h1 := ((q6.mul_left (A t)).mul v6)
      have h2 := p6.mul r6
      simpa [second,turn] using h1.add h2
    · exact (turn_norm (A t) (G t) p q y unit).trans nm


/-- For each nonnegative first-stage index on the conic, the mixed rule
produces arbitrarily large prescribed-coordinate witnesses with that u. -/
theorem vertical {t u : ℤ} (tp : 0≤t) (tm : t≡0 [ZMOD 3])
    (eqn : D u=528*t^2+2016*t+247) (B : ℤ) : ∃ w x y : ℤ,
    B<w ∧ w≡2 [ZMOD 3] ∧ core u 1 w≡3 [ZMOD 9] ∧ x+y=A t ∧
    core u 1 w=x^3+y^3+(w+G t)^3 := by
  let d := -(A t)*G t
  have dp : 0<d := by dsimp [d,A,G]; nlinarith [sq_nonneg t]
  have dm : d≡2 [ZMOD 3] := by
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.1 tm
    have tk : t= -3*k := by omega
    apply Int.modEq_iff_dvd.2; dsimp [d,A,G]; rw [tk]
    exact ⟨-21*k^2+63*k-46,by ring⟩
  obtain ⟨p,q,p1,q0,norm,p6,q6⟩ := unit_mod_six dp dm
  let k := (2*B+2).toNat
  have large : 2*B < (k:ℤ) := by dsimp [k]; omega
  let y := second t p q k
  obtain ⟨_,rlo,v6,r6,nm⟩ := second_props t p q tp p1 q0 norm p6 q6 k
  change _≤y.2 at rlo
  change y.1≡39+17*t [ZMOD 6] at v6
  change y.2≡5*t [ZMOD 6] at r6
  let w := (y.2-G t)/2
  have wr : 2*w+G t=y.2 := by dsimp [w,G]; change y.2%6=(5*t)%6 at r6; omega
  have wh : B<w := by dsimp only [G] at wr; omega
  have wm : w≡2 [ZMOD 3] := by dsimp only [G] at wr; change y.2%6=(5*t)%6 at r6; change w%3=2; omega
  have vm : y.1≡A t [ZMOD 2] := by change y.1%6=(39+17*t)%6 at v6; change y.1%2=(t+5)%2; omega
  have eq : 3*A t*y.1^2+3*G t*(2*w+G t)^2=4*D u-(A t)^3-(G t)^3 := by
    rw [wr,eqn]
    change A t*y.1^2+G t*y.2^2=A t*(39+17*t)^2+G t*(5*t)^2 at nm
    dsimp [A,G] at nm ⊢; linear_combination 3*nm
  obtain ⟨x,z,sm,rep⟩ := (prescribed_pair (D u) w (A t) (G t)).2 ⟨y.1,vm,eq⟩
  have goalrep : core u 1 w=x^3+z^3+(w+G t)^3 := by simpa [core,D] using rep
  have wc : w^3≡ -1 [ZMOD 9] := by
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.1 wm
    have wk : w=2-3*k := by omega
    exact Int.modEq_iff_dvd.2 ⟨3*k^3-6*k^2+4*k-1,by rw [wk]; ring⟩
  have dc : D u≡4 [ZMOD 9] := by
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.1 tm
    have tk : t= -3*k := by omega
    exact Int.modEq_iff_dvd.2 ⟨-528*k^2+672*k-27,by rw [eqn,tk]; ring⟩
  exact ⟨w,x,z,wh,wm,by simpa [core,D] using wc.add dc,sm,goalrep⟩

/-- There are unboundedly many actual integral choices of u at d=1, each
with unboundedly many positive w. Every input and output triple is explicit
in the conclusion. -/
theorem independent_layers (bound : ℤ) : ∃ u t : ℤ, bound<u ∧ 0≤t ∧
    (264*t+504)^2=33*(2*u-3)^2+222303 ∧ ¬3∣u+3 ∧ ∀ B : ℤ, ∃ w x y : ℤ,
    B<w ∧ w≡2 [ZMOD 3] ∧ core u 1 w≡3 [ZMOD 9] ∧ x+y=A t ∧
    core u 1 w=x^3+y^3+(w+G t)^3 ∧
    27*core u 1 w=(u+3)^3+(6-u)^3+(3*w)^3 := by
  let j := (bound+1).toNat
  let t := (RamifiedPell.orbit j).1
  let u := (RamifiedPell.orbit j).2
  obtain ⟨lb,_,_,prim,wm,_,rep,_⟩ := RamifiedPell.witnesses j
  have un (i : ℕ) : (i:ℤ)<(RamifiedPell.orbit i).2 := by
    induction i with
    | zero => decide
    | succ i ih =>
      have il := (RamifiedPell.witnesses i).1
      dsimp only [RamifiedPell.orbit,RamifiedPell.step] at *; push_cast; omega
  have ub : bound<u := lt_of_le_of_lt (show bound≤(j:ℤ) by dsimp [j]; omega) (un j)
  have tp : 0≤t := (Int.natCast_nonneg j).trans lb
  have tm : t≡0 [ZMOD 3] := by change (t+14)%3=2 at wm; change t%3=0; omega
  have eqn : D u=528*t^2+2016*t+247 := by
    change core u 1 (t+14)=(-17-8*t)^3+(22+9*t)^3+(-14-6*t)^3 at rep
    dsimp [core] at rep; dsimp [D]; linear_combination rep
  refine ⟨u,t,ub,tp,(recover_parameter t u).1 eqn,prim,fun B => ?_⟩
  obtain ⟨w,x,y,wh,w3,n3,sm,repr⟩ := vertical tp tm eqn B
  exact ⟨w,x,y,wh,w3,n3,sm,repr,by simpa [core] using (norm_identity u 1 w).symm⟩

/-- A small nontrivial second-orbit example, using the Pell unit 71+6√140. -/
theorem numerical_witness :
    core (17:ℤ) 1 599=214922046 ∧ (214922046:ℤ)=1387^3+(-1382)^3+571^3 ∧
    27*(214922046:ℤ)=20^3+(-11)^3+1797^3 := by decide


namespace Effective

def step₁ (v : ℤ×ℤ) : ℤ×ℤ := (5*v.1+2*v.2+9,12*v.1+5*v.2+30)

def first : ℕ → ℤ×ℤ
  | 0 => (0,8)
  | j+1 => step₁ (step₁ (step₁ (first j)))

def step₂ (t : ℤ) (v : ℤ×ℤ) : ℤ×ℤ :=
  ((2*t+9)*v.1+2*(t+4)*v.2,2*(t+5)*v.1+(2*t+9)*v.2)

def orbit₂ (t : ℤ) : ℕ → ℤ×ℤ
  | 0 => (t+3,t)
  | j+1 => step₂ t (orbit₂ t j)

def firstEq (z : ℤ×ℤ) := D z.2=6*z.1^2+36*z.1+49

theorem first_correct (j : ℕ) : let z := first j;
    (j:ℤ)≤z.1 ∧ (j:ℤ)<z.2 ∧ z.1≡0 [ZMOD 3] ∧ ¬3∣z.2+3 ∧ firstEq z := by
  have inv (p : ℤ×ℤ) (eq : firstEq p) : firstEq (step₁ p) := by
    unfold firstEq step₁ D at *; dsimp; linear_combination eq
  induction j with
  | zero => unfold firstEq D first; decide
  | succ j ih =>
    obtain ⟨lt,lu,m3,u3,eq⟩ := ih
    refine ⟨?_,?_,?_,?_,inv _ (inv _ (inv _ eq))⟩
    all_goals dsimp only [first,step₁] at *
    · push_cast; omega
    · push_cast; omega
    · change (first j).1%3=0 at m3; change _%3=0; omega
    · omega

/-- For a prescribed input, obtain the unique possible nonnegative t by
positive square root and division, then test the new pair difference. -/
theorem recover (t u : ℤ) : D u=6*t^2+36*t+49 ↔ (2*u-3)^2+47=24*(t+3)^2 := by
  unfold D; constructor
  · intro h; linear_combination 4*h
  · intro h; have e : 4*((u^2-3*u+9)-(6*t^2+36*t+49))=0 := by linear_combination h
    linarith only [e]

private theorem state (t : ℤ) (tp : 0≤t) (t3 : t≡0 [ZMOD 3]) (k : ℕ) :
    let y := orbit₂ t k;
    0<y.1 ∧ (k:ℤ)≤y.2 ∧ y.1≡t+3 [ZMOD 2] ∧ y.2≡t [ZMOD 2] ∧
    y.1≡0 [ZMOD 3] ∧ y.2≡0 [ZMOD 3] ∧
    (t+5)*y.1^2-(t+4)*y.2^2=(t+5)*(t+3)^2-(t+4)*t^2 := by
  induction k with
  | zero => exact ⟨by dsimp [orbit₂]; omega,by simpa [orbit₂] using tp,Int.ModEq.refl _,Int.ModEq.refl _,
      (by dsimp [orbit₂]; change t%3=0 at t3; change (t+3)%3=0; omega),t3,rfl⟩
  | succ k ih =>
    obtain ⟨vp,rlo,v2,r2,v3,r3,eq⟩ := ih
    let v := (orbit₂ t k).1
    let r := (orbit₂ t k).2
    change 0<v at vp; change (k:ℤ)≤r at rlo
    have rn : 0≤r := (Int.natCast_nonneg k).trans rlo
    have h2a : 2*(t+4)≡0 [ZMOD 2] := by change _%2=0; omega
    have h2b : 2*(t+5)≡0 [ZMOD 2] := by change _%2=0; omega
    have hp2 : 2*t+9≡1 [ZMOD 2] := by change _%2=1; omega
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · change 0<(2*t+9)*v+2*(t+4)*r
      positivity
    · change (↑(k+1):ℤ) ≤ 2*(t+5)*v+(2*t+9)*r
      have gt := mul_pos (show 0<2*(t+5) by omega) vp
      have ge := mul_nonneg (show 0≤2*t+8 by omega) rn
      push_cast; nlinarith only [gt,ge,rlo]
    · simpa [orbit₂,step₂] using (hp2.mul v2).add (h2a.mul r2)
    · simpa [orbit₂,step₂] using (h2b.mul v2).add (hp2.mul r2)
    · simpa [orbit₂,step₂] using (v3.mul_left (2*t+9)).add (r3.mul_left (2*(t+4)))
    · simpa [orbit₂,step₂] using (v3.mul_left (2*(t+5))).add (r3.mul_left (2*t+9))
    · dsimp only [orbit₂,step₂]; linear_combination eq

/-- The algebraic selector uses both components of the old input. The second
parameter is free, with no search for a fundamental unit. -/
theorem output {u t : ℤ} (tp : 0≤t) (t3 : t≡0 [ZMOD 3]) (eq : D u=6*t^2+36*t+49) (k : ℕ) :
    let v := (orbit₂ t k).1
    let r := (orbit₂ t k).2
    let w := (r+t+4)/2
    let x := (t+5+v)/2
    let y := t+5-x;
    (k:ℤ)≤2*w ∧ w≡2 [ZMOD 3] ∧ core u 1 w≡3 [ZMOD 9] ∧
    core u 1 w=x^3+y^3+(w-t-4)^3 ∧ 27*core u 1 w=(u+3)^3+(6-u)^3+(3*w)^3 := by
  obtain ⟨_,lo,v2,r2,v3,r3,inv⟩ := state t tp t3 k
  let v := (orbit₂ t k).1
  let r := (orbit₂ t k).2
  let w := (r+t+4)/2
  let x := (t+5+v)/2
  let y := t+5-x
  change (k:ℤ)≤2*w ∧ w≡2 [ZMOD 3] ∧ _ ∧ _ ∧ _
  have ww : 2*w=r+t+4 := by dsimp only [w]; change r%2=t%2 at r2; omega
  have xx : 2*x=t+5+v := by dsimp only [x]; change v%2=(t+3)%2 at v2; omega
  have wm : w≡2 [ZMOD 3] := by change t%3=0 at t3; change r%3=0 at r3; change w%3=2; omega
  have wc : w^3≡ -1 [ZMOD 9] := by
    obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.1 wm
    have we : w=2-3*a := by omega
    exact Int.modEq_iff_dvd.2 ⟨3*a^3-6*a^2+4*a-1,by rw [we]; ring⟩
  have dc : D u≡4 [ZMOD 9] := by
    obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.1 t3
    have te : t= -3*a := by omega
    exact Int.modEq_iff_dvd.2 ⟨-6*a^2+12*a-5,by rw [eq,te]; ring⟩
  have identity : 4*(core u 1 w-(x^3+y^3+(w-t-4)^3))=0 := by
    change (t+5)*v^2-(t+4)*r^2=(t+5)*(t+3)^2-(t+4)*t^2 at inv
    unfold D at eq; dsimp only [core,y]
    linear_combination 4*eq-3*inv-3*(t+5)*(2*x-t-5+v)*xx+3*(t+4)*(2*w-t-4+r)*ww
  exact ⟨by change (k:ℤ) ≤ r at lo; omega,wm,by simpa [core,D] using wc.add dc,
    by linarith only [identity],by simpa [core] using (norm_identity u 1 w).symm⟩

/-- A nontrivial effective second-orbit point from the seed. -/
theorem numerical_witness : core (8:ℤ) 1 17=4962 ∧
    (4962:ℤ)=16^3+(-11)^3+13^3 ∧ 27*(4962:ℤ)=11^3+(-2)^3+51^3 := by decide


def works (u w : ℤ) := ¬3∣u+3 ∧ w≡2 [ZMOD 3] ∧ core u 1 w≡3 [ZMOD 9] ∧
  ∃ t x y : ℤ, 0≤t ∧ (2*u-3)^2+47=24*(t+3)^2 ∧ x+y=t+5 ∧
    core u 1 w=x^3+y^3+(w-t-4)^3 ∧ 27*core u 1 w=(u+3)^3+(6-u)^3+(3*w)^3

/-- Actual affine integral inputs with fixed d=1. The first parameter gives
unbounded u, and the second gives unbounded w for every such u. -/
theorem independent_inputs (L : ℤ) : ∃ u : ℤ, L<u ∧ ∀ B : ℤ, ∃ w : ℤ, B<w ∧ works u w := by
  let j := (L+1).toNat
  let t := (first j).1
  let u := (first j).2
  obtain ⟨tlo,ulo,t3,prim,eq⟩ := first_correct j
  have ub : L<u := lt_of_le_of_lt (show L≤(j:ℤ) by dsimp [j]; omega) ulo
  have tp : 0≤t := (Int.natCast_nonneg j).trans tlo
  refine ⟨u,ub,fun B => ?_⟩
  let k := (2*B+2).toNat
  let r := (orbit₂ t k).2
  let v := (orbit₂ t k).1
  let w := (r+t+4)/2
  let x := (t+5+v)/2
  let y := t+5-x
  have kr : 2*B<(k:ℤ) := by dsimp [k]; omega
  obtain ⟨lo,wm,nm,rep,old⟩ := output tp t3 (u:=u) eq k
  change (k:ℤ)≤2*w at lo
  exact ⟨w,by omega,prim,wm,nm,t,x,y,tp,(recover t u).1 eq,by dsimp [y]; ring,rep,old⟩

open Polynomial

theorem zero_of_unbounded_integral_roots (f : ℚ[X]) (h : ∀ B : ℤ, ∃ w : ℤ, B<w ∧ f.eval (w:ℚ)=0) : f=0 := by
  by_contra n
  obtain ⟨M,mx⟩ := f.exists_max_root n
  obtain ⟨B,hb⟩ := exists_int_gt M
  obtain ⟨w,wb,rt⟩ := h B
  exact (not_lt_of_ge (mx w rt)) (hb.trans (by exact_mod_cast wb))

/-- No nonzero polynomial over the rationals vanishes on the successful
integral inputs of the effective mixed selector. -/
theorem dense (F : ℚ[X][X]) (h : ∀ u w : ℤ, works u w →
    (F.map (evalRingHom (u:ℚ))).eval (w:ℚ)=0) : F=0 := by
  apply Polynomial.ext
  intro i
  simp only [coeff_zero]
  apply zero_of_unbounded_integral_roots
  intro B
  obtain ⟨u,ub,vertical⟩ := independent_inputs B
  have mu : F.map (evalRingHom (u:ℚ))=0 := by
    apply zero_of_unbounded_integral_roots
    intro N
    obtain ⟨w,wb,good⟩ := vertical N
    exact ⟨w,wb,h u w good⟩
  exact ⟨u,ub,by simpa using congrArg (fun f : ℚ[X] => f.coeff i) mu⟩

end Effective
end ThreeCubesResearch.RamifiedMixedSelector
