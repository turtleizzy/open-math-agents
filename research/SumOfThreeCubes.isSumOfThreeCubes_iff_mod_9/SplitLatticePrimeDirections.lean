import SplitLatticePrimeCofactor
import PrimeDenominatorClasses
import Mathlib.NumberTheory.FLT.Three

/-! Two parameters select a direction inside each of infinitely many planes
through an ordinary numerator. The analytic input is the existing binary
cubic prime-values hypothesis. -/

namespace ThreeCubesResearch.SplitLatticePrimeDirections

open IntegralSecant SplitLatticeQuadratic PrimeDenominatorForms PrimeDenominatorClasses SumOfThreeCubes

def Y (h : ℤ) : Vector := ![h,-h,1]
def direction (X : Vector) (p h t s : ℤ) : Vector := fun i => t*X i+p*(t+s)*Y h i
def sigma (X : Vector) := X 0+X 1+X 2

def A (X : Vector) (n p h : ℤ) := p^2*n+3*polar X (Y h)+3*p*polar (Y h) X+p^2
def B (X : Vector) (p h : ℤ) := 3*polar X (Y h)+6*p*polar (Y h) X+3*p^2
def C (X : Vector) (p h : ℤ) := 3*p*polar (Y h) X+3*p^2

theorem cubic {X : Vector} {n p : ℤ} (point : total X=n*p^3) (h t s : ℤ) :
    total (direction X p h t s)=p*form (A X n p h) (B X p h) (C X p h) (p^2) t s := by
  unfold total at point
  simp [total,direction,form,A,B,C,Y,polar]
  linear_combination t^3*point

private theorem endpoint {X : Vector} {n p h : ℤ} (hp : Prime p) (p3 : ¬p∣3)
    (px : ¬p∣X 2) (ph : p∣h) : ¬p∣A X n p h := by
  obtain ⟨j,hj⟩ := ph
  rintro ⟨k,hk⟩
  have d : p∣3*(X 2)^2 := by
    refine ⟨k-p*n-3*polar (Y h) X-p-3*j*((X 0)^2-(X 1)^2),?_⟩
    unfold A at hk
    simp [polar,Y] at hk ⊢
    linear_combination hk-3*((X 0)^2-(X 1)^2)*hj
  exact px (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp d).resolve_left p3))

private theorem pair_nonzero {X : Vector} {n p : ℤ} (hp : Prime p) (u : ¬p∣X 2)
    (point : total X=n*p^3) : X 0+X 1≠0 := by
  intro z
  apply u
  apply hp.dvd_of_dvd_pow (n:=3)
  exact ⟨n*p^2,by unfold total at point;linear_combination point-
    ((X 0)^2-X 0*X 1+(X 1)^2)*z⟩

/-- These two linear exclusions on the plane parameter avoid the other two
rational zeros of the ternary Fermat form. -/
def Good (X : Vector) (h : ℤ) := h*sigma X+X 1≠0 ∧ h*sigma X-X 0≠0

theorem irreducible {X : Vector} {n p h : ℤ} (hp : Prime p) (p3 : ¬p∣3)
    (ordinary : ∀ i, ¬p∣X i) (point : total X=n*p^3) (ph : p∣h) (good : Good X h) :
    Irreducible (polynomial (A X n p h) (B X p h) (C X p h) (p^2)) := by
  have nz : A X n p h≠0 := fun e => endpoint hp p3 (ordinary 2) ph (e ▸ dvd_zero p)
  apply irred_of_nonzero nz
  intro t s sn hv
  have e := cubic point h t s
  rw [hv,mul_zero] at e
  let b := p*(t+s)
  let v := direction X p h t s
  have v0 : v 0=t*X 0+b*h := by rfl
  have v1 : v 1=t*X 1-b*h := by dsimp [v,direction,b,Y];ring
  have v2 : v 2=t*X 2+b := by dsimp [v,direction,b,Y];ring
  have D : (v 0)^3+(v 1)^3+(v 2)^3=0 := e
  have tn : t≠0 := by
    intro zero
    rw [zero] at e
    simp [direction,Y,total] at e
    have q : (p*s)^3=0 := by linear_combination e
    exact (pow_ne_zero 3 (mul_ne_zero hp.ne_zero sn)) q
  have cube_pair {a b : ℤ} (eq : a^3+b^3=0) : a+b=0 := by
    have h : a^3=(-b)^3 := by linear_combination eq
    have z := (Odd.strictMono_pow (show Odd 3 by decide)).injective h
    omega
  have z0 : v 0≠0 := by
    intro h0
    have q := cube_pair (a:=v 1) (b:=v 2) (by rw [h0] at D;linear_combination D)
    have zz : t*(h*sigma X-X 0)=0 := by
      unfold sigma;linear_combination h*(q-v1-v2)+(h-1)*(h0-v0)
    exact good.2 ((mul_eq_zero.mp zz).resolve_left tn)
  have z1 : v 1≠0 := by
    intro h1
    have q := cube_pair (a:=v 0) (b:=v 2) (by rw [h1] at D;linear_combination D)
    have zz : t*(h*sigma X+X 1)=0 := by
      unfold sigma;linear_combination h*(q-v0-v2)+(h+1)*(h1-v1)
    exact good.1 ((mul_eq_zero.mp zz).resolve_left tn)
  have z2 : v 2≠0 := by
    intro h2
    have q := cube_pair (a:=v 0) (b:=v 1) (by rw [h2] at D;linear_combination D)
    have qq : t*(X 0+X 1)=0 := by linear_combination q-v0-v1
    exact pair_nonzero hp (ordinary 2) point ((mul_eq_zero.mp qq).resolve_left tn)
  exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) (v 0) (v 1) (-(v 2))
    z0 z1 (neg_ne_zero.mpr z2) (by linear_combination D)

theorem form_data {X : Vector} {n p h : ℤ} (hp : Prime p) (p3 : ¬p∣3)
    (ordinary : ∀ i, ¬p∣X i) (point : total X=n*p^3) (ph : p∣h) (good : Good X h) :
    A X n p h≠0 ∧ IsCoprime (A X n p h) (p^2) ∧
      Irreducible (polynomial (A X n p h) (B X p h) (C X p h) (p^2)) := by
  have nd := endpoint (n:=n) hp p3 (ordinary 2) ph
  exact ⟨fun e => nd (e ▸ dvd_zero _),(hp.coprime_iff_not_dvd.2 nd).symm.pow_right,
    irreducible hp p3 ordinary point ph good⟩

/-- Every good plane through this point has prime cofactors of arbitrarily
large size, with the ordinary input residue and only the polar square left
to check. -/
theorem prime_directions (analytic : TranslatedPrimeValues) {p : ℕ} (pp : p.Prime) (big : 3<p)
    {X : Vector} {n h : ℤ} (ordinary : ∀ i, ¬(p:ℤ)∣X i) (point : total X=n*(p:ℤ)^3)
    (ph : (p:ℤ)∣h) (good : Good X h) (bound : ℕ) :
    ∃ (q : ℕ) (t s r : ℤ), let V := direction X p h t s
      q.Prime ∧ max p bound<q ∧ total V=(p:ℤ)*q ∧ (∀ i, (p:ℤ)∣X i-r*V i) ∧
      ((∃ w : ℤ, 9*(polar V X)^2-12*total V*polar X V=(p:ℤ)^4*w^2) → IsSumOfThreeCubes n) := by
  have hp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using pp)
  have p3 : ¬(p:ℤ)∣3 := by
    have nn : ¬p∣3 := Nat.not_dvd_of_pos_of_lt (by decide) big
    exact_mod_cast nn
  have nd := endpoint (n:=n) hp p3 (ordinary 2) ph
  have An : A X n p h≠0 := fun e => nd (e ▸ dvd_zero _)
  have cop : IsCoprime (A X n p h) ((p:ℤ)^2) := (hp.coprime_iff_not_dvd.2 nd).symm.pow_right
  obtain ⟨q,t,s,qp,gt,_,value⟩ := prime_at_residue analytic An cop (irreducible hp p3 ordinary point ph good)
    1 (by decide) 0 1 (by exact isCoprime_one_left) (max p bound)
  have pn : ¬(p:ℤ)∣(q:ℤ) := by
    have ne : p≠q := ne_of_lt ((le_max_left _ _).trans_lt gt)
    exact_mod_cast (show ¬p∣q from fun h => ne ((Nat.prime_dvd_prime_iff_eq pp qp).1 h))
  have tunit : ¬(p:ℤ)∣t := by
    rintro ⟨k,tk⟩
    apply pn
    rw [←value,tk]
    refine ⟨A X n p h*p^2*k^3+B X p h*p*k^2*s+C X p h*k*s^2+p*s^3,?_⟩
    unfold form;ring
  obtain ⟨u,r,bez⟩ := hp.coprime_iff_not_dvd.2 tunit
  let V := direction X p h t s
  have lead : total V=(p:ℤ)*q := (cubic point h t s).trans (by rw [value])
  have align (i : Fin 3) : (p:ℤ)∣X i-r*V i := by
    refine ⟨u*X i-r*(t+s)*Y h i,?_⟩
    unfold V direction; linear_combination -X i*bez
  refine ⟨q,t,s,r,qp,gt,lead,align,?_⟩
  rintro ⟨w,hw⟩
  let U : Vector := fun i => (X i-r*V i)/p
  have rep : onLine U V r p=X := by
    funext i
    have val := Int.ediv_mul_cancel (align i)
    dsimp [onLine,U];linear_combination val
  have pr : IsCoprime (p:ℤ) r := ⟨u,t,by linear_combination bez⟩
  apply SplitLatticePrimeCofactor.cancellation (s:=w) hp.ne_zero pr
    (Int.prime_iff_natAbs_prime.2 (by simpa using qp)) lead (rep ▸ point)
  dsimp only
  rw [rep]
  exact hw

/-- Arbitrarily large h satisfy both linear exclusions and h≡0 modulo p. -/
theorem good_planes (X : Vector) {p : ℤ} (pp : 0<p) (x : X 0≠0) (y : X 1≠0) (bound : ℤ) :
    ∃ h : ℤ, bound<h ∧ p∣h ∧ Good X h := by
  let k := |bound|+|X 0|+|X 1|+1
  let h := p*k
  have kp : 0<k := by dsimp [k];positivity
  have hk : k≤h := by dsimp [h]; nlinarith [mul_nonneg (show 0≤p-1 by omega) kp.le]
  have hi : bound<h := by dsimp [k] at hk; linarith [le_abs_self bound,abs_nonneg (X 0),abs_nonneg (X 1)]
  have xh : |X 0|<h := by dsimp [k] at hk;linarith [abs_nonneg bound,abs_nonneg (X 1)]
  have yh : |X 1|<h := by dsimp [k] at hk;linarith [abs_nonneg bound,abs_nonneg (X 0)]
  refine ⟨h,hi,⟨k,rfl⟩,?_⟩
  by_cases zero : sigma X=0
  · simpa [Good,zero] using And.intro y x
  have s : 1≤|sigma X| := by have pos := abs_pos.mpr zero;omega
  have m : h≤|h*sigma X| := by
    rw [abs_mul,abs_of_pos (by omega : 0<h)]
    nlinarith [mul_nonneg (show 0≤h by omega) (sub_nonneg.mpr s)]
  constructor
  · intro eq
    rw [show h*sigma X= -X 1 by omega,abs_neg] at m
    omega
  · intro eq
    rw [show h*sigma X=X 0 by omega] at m
    omega

def det (X U V : Vector) := X 0*(U 1*V 2-U 2*V 1)-X 1*(U 0*V 2-U 2*V 0)+X 2*(U 0*V 1-U 1*V 0)

/-- Two different parameters select genuinely different planes through X. -/
theorem distinct_planes {X : Vector} {n p h k : ℤ} (hp : Prime p) (u : ¬p∣X 2)
    (point : total X=n*p^3) (ne : h≠k) : det X (Y h) (Y k)≠0 := by
  have e : det X (Y h) (Y k)=(k-h)*(X 0+X 1) := by simp [det,Y];ring
  rw [e]
  exact mul_ne_zero (sub_ne_zero.mpr ne.symm) (pair_nonzero hp u point)

end ThreeCubesResearch.SplitLatticePrimeDirections
