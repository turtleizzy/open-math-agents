import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Explicit cancellation for representations with a pair sum divisible by
`p³`. A rational point on an auxiliary Fermat cubic prescribes the ratio of
the third coordinate to that pair sum. Every odd `p` admits infinitely many
distinct ratios, including when the original triple is primitive modulo `p`. -/

namespace ThreeCubesResearch.SplitPrimeCancellation
open SumOfThreeCubes

structure Slope where
  u : ℤ
  v : ℤ
  t : ℤ

def onCubic (p : ℤ) (P : Slope) : Prop := P.u^3+P.v^3=2*(p^6-1)*P.t^3

def seed (p : ℤ) : Slope := ⟨p^2+p-1,p^2-p-1,1⟩

theorem seed_valid (p : ℤ) : onCubic p (seed p) := by unfold onCubic seed; dsimp; ring

/-- The third intersection with the tangent on the auxiliary Fermat cubic. -/
def tangent (P : Slope) : Slope :=
  ⟨P.u*(P.u^3+2*P.v^3),-P.v*(2*P.u^3+P.v^3),P.t*(P.u^3-P.v^3)⟩

theorem tangent_valid {p : ℤ} {P : Slope} (h : onCubic p P) : onCubic p (tangent P) := by
  unfold onCubic at h ⊢; simp only [tangent]
  linear_combination (P.u^3-P.v^3)^3*h

def slopes (p : ℤ) : ℕ → Slope
  | 0 => seed p
  | k+1 => tangent (slopes p k)

theorem slopes_valid (p : ℤ) (k : ℕ) : onCubic p (slopes p k) := by
  induction k with
  | zero => exact seed_valid p
  | succ k ih => exact tangent_valid ih

private theorem residue (p : ℤ) (hp : p%2=1) (k : ℕ) :
    let P := slopes p k; (P.u:ZMod 2)=1 ∧ (P.v:ZMod 2)=1 ∧ ((P.u-P.v:ℤ):ZMod 4)=2 := by
  have h : (p:ZMod 2)=1 := (ZMod.intCast_eq_intCast_iff p 1 2).2 (by exact hp)
  have pp : ((2*p:ℤ):ZMod 4)=2 := by
    apply (ZMod.intCast_eq_intCast_iff _ 2 4).2
    change (2*p)%4=2; omega
  induction k with
  | zero =>
    change ((p^2+p-1:ℤ):ZMod 2)=1 ∧ ((p^2-p-1:ℤ):ZMod 2)=1 ∧ ((p^2+p-1-(p^2-p-1):ℤ):ZMod 4)=2
    rw [show p^2+p-1-(p^2-p-1)=2*p by ring]; refine ⟨?_,?_,pp⟩ <;> push_cast <;> simp [h]
  | succ k ih =>
    let P := slopes p k
    have hu : (P.u:ZMod 2)=1 := ih.1
    have hv : (P.v:ZMod 2)=1 := ih.2.1
    have mod4 (e : ℤ) (ho : (e:ZMod 2)=1) : (e:ZMod 4)=1 ∨ (e:ZMod 4)=3 := by
      have ee : e ≡ 1 [ZMOD 2] := (ZMod.intCast_eq_intCast_iff _ 1 2).1 ho
      change e%2=1 at ee
      rcases (show e%4=1 ∨ e%4=3 by omega) with z|z
      · exact Or.inl ((ZMod.intCast_eq_intCast_iff _ 1 4).2 z)
      · exact Or.inr ((ZMod.intCast_eq_intCast_iff _ 3 4).2 z)
    change (((tangent P).u:ℤ):ZMod 2)=1 ∧ (((tangent P).v:ℤ):ZMod 2)=1 ∧ (((tangent P).u-(tangent P).v:ℤ):ZMod 4)=2
    simp only [tangent]; push_cast
    refine ⟨by simp [hu,hv]; decide,by simp [hu,hv]; decide,?_⟩
    rcases mod4 P.u hu with hu|hu <;> rcases mod4 P.v hv with hv|hv <;> rw [hu,hv] <;> decide

/-- The denominator of the auxiliary point in degree `k` has exactly
`k` factors of 2. Both numerators are odd. -/
theorem denominator_order (p : ℤ) (hp : p%2=1) (k : ℕ) :
    ∃ q : ℤ, (slopes p k).t=2^k*q ∧ q%2=1 := by
  induction k with
  | zero => exact ⟨1,by rfl,by decide⟩
  | succ k ih =>
    let P := slopes p k
    obtain ⟨q,ht,hq⟩ := ih
    have hs := residue p hp k
    have hmod : ((P.u^3-P.v^3:ℤ):ZMod 4)=2 := by
      have cubeMod (e : ℤ) (he : (e:ZMod 2)=1) : (e:ZMod 4)^3=e := by
        have z : e%2=1 := (ZMod.intCast_eq_intCast_iff _ 1 2).1 he
        rcases (show e%4=1 ∨ e%4=3 by omega) with h|h
        · rw [show (e:ZMod 4)=1 from (ZMod.intCast_eq_intCast_iff _ 1 4).2 h]; decide
        · rw [show (e:ZMod 4)=3 from (ZMod.intCast_eq_intCast_iff _ 3 4).2 h]; decide
      push_cast; rw [cubeMod P.u hs.1,cubeMod P.v hs.2.1]; exact_mod_cast hs.2.2
    have red : (P.u^3-P.v^3)%4=2 := (ZMod.intCast_eq_intCast_iff _ 2 4).1 hmod
    let c := (P.u^3-P.v^3)/2
    have cc : P.u^3-P.v^3=2*c := by dsimp [c]; omega
    have cm : c%2=1 := by dsimp [c]; omega
    refine ⟨q*c,?_,by rw [Int.mul_emod,hq,cm]; decide⟩
    change P.t*(P.u^3-P.v^3)=2^(k+1)*(q*c)
    rw [cc,show P.t=2^k*q from ht,pow_succ]; ring

/-- Coordinatewise division by `p` is unnecessary whenever the two stated
linear conditions on the input hold for one of the auxiliary slopes. -/
theorem cancel {p n x y z s : ℤ} (pzero : p≠0) (P : Slope) (hP : onCubic p P)
    (he : p^3*n=x^3+y^3+z^3) (hxy : x+y=2*p^3*P.t*s) (hz : z= -p*P.u*s) :
    IsSumOfThreeCubes n := by
  let a := x-p^3*P.t*s
  refine ⟨a+P.t*s,-a+P.t*s,P.v*s,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 pzero)
  rw [he,hz,show y=2*p^3*P.t*s-x by linarith only [hxy]]
  dsimp [a]; unfold onCubic at hP
  linear_combination -(p*s)^3*hP

/-- Keeping the original difference `x-y` and canceling the factor `p³`
in the pair sum works exactly when a single integer is a cube. -/
theorem same_difference_iff {p n x y d w : ℤ} (hp : p%2=1)
    (he : p^3*n=x^3+y^3+(p*w)^3) (hxy : x+y=p^3*d) :
    (∃ X Y Z : ℤ, X+Y=d ∧ X-Y=x-y ∧ n=X^3+Y^3+Z^3) ↔
      ∃ Z : ℤ, 4*(Z^3-w^3)=(p^6-1)*d^3 := by
  have pz : p≠0 := by omega
  have orig : 4*n=4*w^3+p^6*d^3+3*d*(x-y)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 pz)
    linear_combination 4*he+(x-y)^2*3*hxy+
      ((x+y)^2+(x+y)*(p^3*d)+(p^3*d)^2)*hxy
  constructor
  · rintro ⟨X,Y,Z,hs,hd,hn⟩
    refine ⟨Z,?_⟩
    rw [← hs,← hd] at orig
    rw [← hs]; linear_combination orig-4*hn
  · rintro ⟨Z,hz⟩
    have ep : p^3 ≡ 1 [ZMOD 2] := by simpa only [one_pow] using (show p ≡ 1 [ZMOD 2] from hp).pow 3
    have oddp : p^3%2=1 := ep
    let b := (p^3-1)/2
    have eb : p^3=2*b+1 := by dsimp [b]; omega
    let X := x-b*d
    let Y := y-b*d
    have hs : X+Y=d := by dsimp [X,Y]; linear_combination hxy+d*eb
    have hd : X-Y=x-y := by dsimp [X,Y]; ring
    refine ⟨X,Y,Z,hs,hd,?_⟩
    rw [← hs,← hd] at orig
    rw [← hs] at hz
    have e : 4*(n-(X^3+Y^3+Z^3))=0 := by linear_combination orig-hz
    linarith only [e]

/-- Successive slopes have distinct ratios, as seen at the prime 2. -/
theorem distinct_slopes {p : ℤ} (hp : p%2=1) {i j : ℕ} (hij : i<j) :
    (slopes p i).u*(slopes p j).t≠(slopes p j).u*(slopes p i).t := by
  intro e
  obtain ⟨a,ha,hoa⟩ := denominator_order p hp i
  obtain ⟨b,hb,hob⟩ := denominator_order p hp j
  obtain ⟨k,hk⟩ : ∃ k : ℕ, j=i+(k+1) := ⟨j-i-1,by omega⟩
  rw [ha,hb,hk,pow_add,pow_succ] at e
  have cancel : (2:ℤ)^i*((slopes p i).u*2^k*2*b)=(2:ℤ)^i*((slopes p (i+(k+1))).u*a) := by linear_combination e
  have ee := mul_left_cancel₀ (show (2:ℤ)^i≠0 by positivity) cancel
  have mod2 := congrArg (Int.castRingHom (ZMod 2)) ee
  simp only [map_mul,map_pow,map_ofNat] at mod2
  have hz : (2:ZMod 2)=0 := by decide
  have aa : (a:ZMod 2)=1 := (ZMod.intCast_eq_intCast_iff _ 1 2).2 hoa
  have ou : ((slopes p (i+(k+1))).u:ZMod 2)=1 := (residue p hp _).1
  change ((slopes p i).u:ZMod 2)*2^k*2*b=((slopes p (i+(k+1))).u:ZMod 2)*a at mod2
  simp [hz,ou,aa] at mod2

/-- An unbounded family in the public cancellation problem. Its inputs have
primitive numerators modulo `p`, and the corresponding `m` is 5 modulo 9. -/
theorem forbidden_core_examples (p : ℕ) (hp : p.Prime) (hs : p%3=1) (bound : ℤ) :
    ∃ m x y z : ℤ, bound < m ∧ m ≡ 5 [ZMOD 9] ∧ ¬(p:ℤ)∣x ∧
      (p:ℤ)^3*(27*m)=x^3+y^3+z^3 ∧ IsSumOfThreeCubes (27*m) := by
  have p7 : 7≤p := by by_contra! hh; interval_cases p <;> norm_num at *
  let P := seed (p:ℤ)
  let k := |bound|+1
  let a := 9*(p:ℤ)*k+4
  let m := 2*a^2+27*(2+P.v^3)
  let x := a+(p:ℤ)^3*9
  let y := -a+(p:ℤ)^3*9
  let z := -(p:ℤ)*P.u*9
  have u : 0≤P.v := by
    dsimp [P,seed]
    have : (7:ℤ)≤p := by exact_mod_cast p7
    nlinarith [sq_nonneg ((p:ℤ)-2)]
  have pos : bound < m := by
    have pk : 1≤k := by dsimp [k]; linarith only [abs_nonneg bound]
    have bk : bound<k := by dsimp [k]; linarith only [le_abs_self bound]
    have pp : 1≤(p:ℤ) := by exact_mod_cast hp.one_le
    have ak : k<a := by dsimp [a]; nlinarith [mul_nonneg (sub_nonneg.mpr pp) (by linarith : 0≤k)]
    dsimp [m]; nlinarith [pow_nonneg u 3,sq_nonneg (a-1)]
  have mod9 : m ≡ 5 [ZMOD 9] := by
    apply Int.modEq_of_dvd
    refine ⟨-(18*(p:ℤ)^2*k^2+16*(p:ℤ)*k+3*P.v^3+9),?_⟩
    dsimp [m,a]; ring
  have prim : ¬(p:ℤ)∣x := by
    intro h
    have hd : (p:ℤ)∣4 := by
      obtain ⟨r,hr⟩ := h; exact ⟨r-9*k-9*(p:ℤ)^2,by dsimp [x,a] at hr; linear_combination hr⟩
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<4) (by omega : 4<p)) (by exact_mod_cast hd)
  have eqn : (p:ℤ)^3*(27*m)=x^3+y^3+z^3 := by
    dsimp [m,x,y,z,P,seed]; ring
  exact ⟨m,x,y,z,pos,mod9,prim,eqn,cancel (s:=9) (by exact_mod_cast hp.ne_zero) P (seed_valid _) eqn
    (by dsimp [x,y,P,seed]; ring) (by rfl)⟩

/-- Multiplication by `(a+bω)³` in the Eisenstein integers, with `ω²+ω+1=0`,
puts `p³` into the quadratic factor of `x³+y³` for `p=a²-ab+b²`. -/
theorem eisenstein_factor (a b u v : ℤ) :
    let p := a^2-a*b+b^2
    let A := a^3+b^3-3*a*b^2
    let B := 3*a*b*(a-b)
    let x := A*u-B*v
    let y := B*u+(A-B)*v
    x^3+y^3=p^3*((A+B)*u+(A-2*B)*v)*(u^2-u*v+v^2) := by dsimp; ring

/-- Removing a split Eisenstein factor of norm `p³` gives the full
parametrization of the branch with one `p`-divisible coordinate and
`p∤x+y`. Interchanging `x` and `y` exchanges the two conjugate factors. -/
theorem extract_conjugate {p A B n x y z : ℤ} (hp : Prime p) (hnorm : A^2-A*B+B^2=p^3)
    (hB : ¬p∣B) (hdisc : ¬p∣2*A-B) (he : p^3*n=x^3+y^3+z^3)
    (zero : p∣z) (unit : ¬p∣x+y) :
    ∃ u v : ℤ, (x=A*u-B*v ∧ y=B*u+(A-B)*v) ∨ (y=A*u-B*v ∧ x=B*u+(A-B)*v) := by
  obtain ⟨w,hw⟩ := zero
  have pq : p^3∣x^2-x*y+y^2 := (hp.coprime_iff_not_dvd.2 unit).pow_left.dvd_of_dvd_mul_left
    (show p^3∣(x+y)*(x^2-x*y+y^2) from ⟨n-w^3,by rw [hw] at he; linear_combination -he⟩)
  obtain ⟨f,hf⟩ := pq
  have yz : ¬p∣y := by
    intro hd
    have xx : p∣x^2 := by
      obtain ⟨t,ht⟩ := hd
      refine ⟨p^2*f+x*t-p*t^2,?_⟩; rw [ht] at hf; linear_combination hf
    exact unit (dvd_add (hp.dvd_of_dvd_pow xx) hd)
  let L := B*x-A*y
  let K := B*x+(A-B)*y
  have prod : p^3∣L*K := ⟨B^2*f-y^2,by dsimp [L,K]; linear_combination B^2*hf-y^2*hnorm⟩
  have branches : p^3∣L ∨ p^3∣K := by
    by_cases h : p∣L
    · have other : ¬p∣K := by
        intro h'; obtain ⟨r,hr⟩ := dvd_sub h' h
        have hprod : p∣(2*A-B)*y := ⟨r,by dsimp [L,K] at hr; linear_combination hr⟩
        exact (hp.dvd_mul.mp hprod).elim hdisc yz
      exact Or.inl ((hp.coprime_iff_not_dvd.2 other).pow_left.dvd_of_dvd_mul_right prod)
    exact Or.inr ((hp.coprime_iff_not_dvd.2 h).pow_left.dvd_of_dvd_mul_left prod)
  have solve (x y : ℤ) (div : p^3∣B*x-A*y) : ∃ u v : ℤ, x=A*u-B*v ∧ y=B*u+(A-B)*v := by
    obtain ⟨t,ht⟩ := div
    have p3 : p^3≠0 := pow_ne_zero _ hp.ne_zero
    obtain ⟨u,hu⟩ : p^3∣(A-B)*x+B*y := (hp.coprime_iff_not_dvd.2 hB).pow_left.dvd_of_dvd_mul_left
      (show p^3∣B*((A-B)*x+B*y) from ⟨(A-B)*t+y,by linear_combination (A-B)*ht+y*hnorm⟩)
    refine ⟨u,-t,?_,?_⟩ <;> apply mul_left_cancel₀ p3
    · linear_combination A*hu+B*ht-x*hnorm
    · linear_combination B*hu-(A-B)*ht-y*hnorm
  rcases branches with h|h
  · obtain ⟨u,v,sol⟩ := solve x y h; exact ⟨u,v,Or.inl sol⟩
  · obtain ⟨r,hr⟩ := h
    have swapped : p^3∣B*y-A*x := (hp.coprime_iff_not_dvd.2 hB).pow_left.dvd_of_dvd_mul_left
      (show p^3∣B*(B*y-A*x) from ⟨y-A*r,by dsimp [K] at hr; linear_combination -A*hr+y*hnorm⟩)
    obtain ⟨u,v,sol⟩ := solve y x swapped; exact ⟨u,v,Or.inr sol⟩

/-- A split-prime cancellation on the congruence branch `37∤x+y`, including
primitive numerators at 37. The free parameters are the two coefficients of
the remaining Eisenstein integer after removing `(7+3ω)³`. -/
theorem cancel_37 (u v n : ℤ)
    (he : 37^3*n=(181*u-252*v)^3+(252*u-71*v)^3+(-37*(7*u-2*v))^3) :
    IsSumOfThreeCubes n := by
  refine ⟨-3*u+v,-2*u+3*v,5*u-7*v,?_⟩
  have h : 37^3*(n-((-3*u+v)^3+(-2*u+3*v)^3+(5*u-7*v)^3))=0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))

/-- The corresponding identity at `(7+ω)³=323+126ω`, of norm `43³`. -/
theorem cancel_43 (u v n : ℤ)
    (he : 43^3*n=(323*u-126*v)^3+(126*u+197*v)^3+(-43*(7*u-5*v))^3) :
    IsSumOfThreeCubes n := by
  refine ⟨-3*u+8*v,2*u-7*v,5*u+3*v,?_⟩
  have h : 43^3*(n-((-3*u+8*v)^3+(2*u-7*v)^3+(5*u+3*v)^3))=0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))

/-- The denominator-37 examples have unbounded forbidden cores, with all
three flex coordinates at infinity different from the rational-pair branch. -/
theorem nonrational_flex_examples (bound : ℤ) : ∃ m x y z : ℤ,
    bound < m ∧ m ≡ 4 [ZMOD 9] ∧ ¬37∣x+y ∧ 37∣z ∧
      37^3*(27*m)=x^3+y^3+z^3 ∧ IsSumOfThreeCubes (27*m) := by
  let k := |bound|+1
  let u := 21+8991*k
  let x := 181*u-252*4
  let y := 252*u-71*4
  let z := -37*(7*u-2*4)
  let m := ((-3*u+4)^3+(-2*u+3*4)^3+(5*u-7*4)^3)/27
  let q := 2422717287570*k^3 + 11443079466*k^2 + 17384598*k + 8302
  have mq : m=q := by
    dsimp only [m]
    apply Int.ediv_eq_of_eq_mul_left (by decide : (27:ℤ)≠0)
    dsimp [q,u]; ring
  have e : (27:ℤ)*m=(-3*u+4)^3+(-2*u+3*4)^3+(5*u-7*4)^3 := by
    rw [mq]; dsimp [q,u]; ring
  have lower : bound < m := by
    rw [mq]; dsimp only [q]
    have kpos : 0≤k := by dsimp [k]; positivity
    have lower : bound<k := by dsimp [k]; linarith only [le_abs_self bound]
    nlinarith only [lower,kpos,sq_nonneg k,pow_nonneg kpos 3]
  have mod9 : m ≡ 4 [ZMOD 9] := by
    rw [mq]; change q%9=4
    dsimp only [q]; omega
  have notdvd : ¬37∣x+y := by dsimp only [x,y,u]; omega
  have star : 37^3*(27*m)=x^3+y^3+z^3 := by rw [e]; dsimp [x,y,z]; ring
  exact ⟨m,x,y,z,lower,mod9,notdvd,⟨-(7*u-8),by dsimp [z]; ring⟩,star,cancel_37 u 4 (27*m) star⟩

end ThreeCubesResearch.SplitPrimeCancellation
