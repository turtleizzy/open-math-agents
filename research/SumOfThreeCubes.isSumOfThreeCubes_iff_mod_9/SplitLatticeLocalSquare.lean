import SplitLatticePrimeDirections
import BinaryCubicSurjectivity
import PairSumFibers

/-! At the split denominator prime the polar discriminant can always be
made a nonzero square, compatibly with a unit prime-cofactor value. -/

namespace ThreeCubesResearch.SplitLatticeLocalSquare

open IntegralSecant SplitLatticeQuadratic SplitLatticePrimeDirections Polynomial

def scaled (X : Vector) (n p h t b : ℤ) :=
  let a := polar X (Y h)
  let c := polar (Y h) X
  (9*c^2-12*a)*b^4-12*a*b*n*t^3-18*c*b^2*n*p*t^2-12*b^3*n*p^2*t-3*n^2*p^2*t^4

theorem identity {X : Vector} {n p : ℤ} (point : total X=n*p^3) (h t s : ℤ) :
    let V := direction X p h t s
    9*(polar V X)^2-12*total V*polar X V=p^4*scaled X n p h t (t+s) := by
  let V := direction X p h t s
  let a := polar X (Y h)
  let c := polar (Y h) X
  let b := t+s
  have P : polar X V=t*(n*p^3)+p*b*a := by
    dsimp [V,direction,b,a,polar,Y];unfold total at point;linear_combination t*point
  have Q : polar V X=t^2*(n*p^3)+2*t*p*b*a+p^2*b^2*c := by
    dsimp [V,direction,b,a,c,polar,Y];unfold total at point;linear_combination t^2*point
  have R : total V=t^3*(n*p^3)+3*t^2*p*b*a+3*t*p^2*b^2*c+p^3*b^3 := by
    dsimp [V,direction,b,a,c,polar,Y,total];unfold total at point;linear_combination t^3*point
  change 9*(polar V X)^2-12*total V*polar X V=p^4*((9*c^2-12*a)*b^4-12*a*b*n*t^3-
    18*c*b^2*n*p*t^2-12*b^3*n*p^2*t-3*n^2*p^2*t^4)
  rw [P,Q,R];ring

theorem mod_denominator {p : ℕ} (X : Vector) (n h t b : ℤ) (ph : (p:ℤ)∣h) :
    (scaled X n p h t b:ZMod p)= -3*(X 2:ZMod p)^2*b*((b:ZMod p)^3+4*(n:ZMod p)*t^3) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd h p).2 ph
  dsimp [scaled,polar,Y]
  push_cast
  simp [hz]
  ring

private theorem prime_factor {p : ℕ} [Fact p.Prime] (hp : 11≤p) {j : ℕ} (jp : 0<j) (js : j<11) :
    (j:ZMod p)≠0 := by
  intro e
  have d := (ZMod.natCast_eq_zero_iff j p).1 e
  have le := Nat.le_of_dvd jp d
  omega

/-- Nonzero coordinates on the Mordell fiber are obtained from the binary
cubic xy(x+y), with a permutation when a first solution has y/x=−1/2. -/
theorem regular_ratio {p : ℕ} [Fact p.Prime] (hp : 11≤p) (n : ZMod p) :
    ∃ t w : ZMod p, t≠0 ∧ w≠0 ∧ w^2=1+4*n*t^3 := by
  by_cases z : n=0
  · exact ⟨1,1,one_ne_zero,one_ne_zero,by simp [z]⟩
  have cube_disc : BinaryCubicValues.discriminant (0:ZMod p) 1 1 0≠0 := by
    simp [BinaryCubicValues.discriminant]
  obtain ⟨x,y,eq⟩ := BinaryCubicValues.nonsingular_surjective hp cube_disc z
  have v : x*y*(x+y)=n := by
    simp [BinaryCubicValues.form] at eq
    linear_combination eq
  have xn : x≠0 := by intro h;apply z;simpa [h] using v.symm
  have yn : y≠0 := by intro h;apply z;simpa [h] using v.symm
  by_cases ok : x+2*y≠0
  · refine ⟨x⁻¹,(x+2*y)/x,inv_ne_zero xn,div_ne_zero ok xn,?_⟩
    field_simp [xn];linear_combination 4*v
  · have e : x+2*y=0 := not_ne_iff.mp ok
    have three : (3:ZMod p)≠0 := prime_factor hp (by decide : 0<3) (by decide)
    refine ⟨y⁻¹,3,inv_ne_zero yn,three,?_⟩
    field_simp [yn]
    linear_combination 4*v-4*y*(x-y)*e

private theorem sqrt_minus_three {p : ℕ} [Fact p.Prime] (hp : 11≤p) (split : p%3=1) :
    ∃ s : ZMod p, s≠0 ∧ s^2= -3 := by
  obtain ⟨u,ord⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3 (by rw [Fintype.card_units,ZMod.card];omega)
  have power : u^3=1 := by rw [←ord];exact pow_orderOf_eq_one _
  have ne : (u:ZMod p)≠1 := by intro h;have h1 : u=1 := Units.ext h;simp [h1] at ord
  have e : (u:ZMod p)^3=1 := congrArg (fun q : (ZMod p)ˣ => (q:ZMod p)) power
  have rr := (mul_eq_zero.mp (show ((u:ZMod p)-1)*((u:ZMod p)^2+u+1)=0 by
    linear_combination e)).resolve_left (sub_ne_zero.mpr ne)
  have sq : (2*(u:ZMod p)+1)^2= -3 := by linear_combination 4*rr
  refine ⟨2*(u:ZMod p)+1,?_,sq⟩
  intro bad
  have three : (3:ZMod p)≠0 := prime_factor hp (by decide : 0<3) (by decide)
  simp [bad,three] at sq

/-- A whole residue class of parameter pairs gives a nonzero square at the
denominator prime and a unit value of the quotient binary cubic. -/
theorem choose_residue {p : ℕ} [Fact p.Prime] (hp : 11≤p) (split : p%3=1) {X : Vector}
    (n h : ℤ) (ph : (p:ℤ)∣h) (px : ¬(p:ℤ)∣X 2) :
    ∃ T S w : ZMod p, w≠0 ∧ ∀ t s : ℤ, (t:ZMod p)=T → (s:ZMod p)=S →
      (scaled X n p h t (t+s):ZMod p)=w^2 ∧
      ((PrimeDenominatorForms.form (A X n p h) (B X p h) (C X p h) ((p:ℤ)^2) t s:ℤ):ZMod p)≠0 := by
  obtain ⟨t0,v,tne,vne,vv⟩ := regular_ratio hp (n:ZMod p)
  obtain ⟨d,dne,dd⟩ := sqrt_minus_three hp split
  have xne : (X 2:ZMod p)≠0 := fun bad => px ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 bad)
  refine ⟨t0,1-t0,d*(X 2:ZMod p)*v,mul_ne_zero (mul_ne_zero dne xne) vne,?_⟩
  intro t s tt ss
  have sum : ((t+s:ℤ):ZMod p)=1 := by push_cast;rw [tt,ss];ring
  constructor
  · rw [mod_denominator X n h t _ ph,sum,tt]
    rw [mul_pow,mul_pow,dd,vv];ring
  · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd h p).2 ph
    have three : (3:ZMod p)≠0 := prime_factor hp (by decide : 0<3) (by decide)
    have eq : ((PrimeDenominatorForms.form (A X n p h) (B X p h) (C X p h) ((p:ℤ)^2) t s:ℤ):ZMod p)
        =3*(X 2:ZMod p)^2*t0^2 := by
      dsimp [PrimeDenominatorForms.form,A,B,SplitLatticePrimeDirections.C,polar,Y]
      push_cast
      simp [hz,tt,ss]
      ring
    rw [eq];exact mul_ne_zero (mul_ne_zero three (pow_ne_zero _ xne)) (pow_ne_zero _ tne)

/-- A nonzero square residue at an odd prime gives an actual p-adic
integer square root of the scaled discriminant. -/
theorem square_lift {p : ℕ} [Fact p.Prime] (hp : 11≤p) (m : ℤ) {w : ZMod p} (wn : w≠0)
    (sq : (m:ZMod p)=w^2) : ∃ s : ℤ_[p], s^2=(m:ℤ_[p]) := by
  let L : ℤ[X] := X^2-Polynomial.C m
  let r : ℤ := w.val
  have wr : (r:ZMod p)=w := by simp [r]
  have val : ((L.eval r:ℤ):ZMod p)=0 := by simp [L,wr,sq]
  have sl : L.derivative.eval r=2*r := by simp [L]
  have two : (2:ZMod p)≠0 := prime_factor hp (by decide : 0<2) (by decide)
  obtain ⟨s,es,_⟩ := PairSumFibers.hensel_simple L r val (by rw [sl];push_cast;rw [wr];exact mul_ne_zero two wn)
  refine ⟨s,?_⟩
  simpa [L,sub_eq_zero] using es

end ThreeCubesResearch.SplitLatticeLocalSquare
