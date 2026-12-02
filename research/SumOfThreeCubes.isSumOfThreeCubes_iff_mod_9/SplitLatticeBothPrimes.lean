import SplitLatticeLiftedPrimes
import CubicCancellation

/-! The irreducible binary cofactor form and its quadratic polar have no
common root in a good plane. Their resultant controls the auxiliary prime. -/

namespace ThreeCubesResearch.SplitLatticeBothPrimes

open IntegralSecant SplitLatticeQuadratic SplitLatticePrimeDirections SplitLatticeLocalSquare
open PrimeDenominatorForms PrimeDenominatorClasses SumOfThreeCubes

private theorem cubic_bound {a b c d e f g : ℤ} (an : a≠0) (gn : g≠0) (cp : IsCoprime a d)
    (ir : Irreducible (polynomial a b c d)) :
    ∃ R : ℤ, R≠0 ∧ ∀ t s k : ℤ, IsCoprime t s → k∣form a b c d t s →
      k∣form 0 e f g t s → k∣R := by
  let P : CubicPath.Point ℤ := ![0,0,0,a]
  let Q : CubicPath.Point ℤ := ![e,e,e,b]
  let U : CubicPath.Point ℤ := ![f,f,f,c]
  let V : CubicPath.Point ℤ := ![g,g,g,d]
  have co := CubicCancellation.endpoint_coprime (b:=b) (c:=c) (e:=0) (f:=e) (g:=f) (h:=g)
    an cp ir (by simpa using Ne.symm (mul_ne_zero an gn))
  have cond (i : Fin 3) : IsCoprime (CubicCancellation.coordinates P Q U V 3)
      (CubicCancellation.coordinates P Q U V i.castSucc) := by
    fin_cases i <;> exact co
  obtain ⟨R,rn,bound⟩ := CubicCancellation.bound_of_coordinates P Q U V an cond
  refine ⟨R,rn,fun t s k hs h1 h2 => ?_⟩
  exact bound t s k hs h1 0 h2

/-- Only finitely many prime values on each good plane can divide the polar. -/
theorem reverse_polar_bound {X : Vector} {n p h : ℤ} (hp : Prime p) (p3 : ¬p∣3)
    (ordinary : ∀ i, ¬p∣X i) (point : total X=n*p^3) (ph : p∣h) (good : Good X h) :
    ∃ R : ℤ, R≠0 ∧ ∀ (t s : ℤ) (q : ℕ), q.Prime → total (direction X p h t s)=p*q →
      (q:ℤ)∣polar (direction X p h t s) X → (q:ℤ)∣R := by
  let a := polar X (Y h)
  let b := polar (Y h) X
  let e := n*p^3+2*p*a+p^2*b
  let f := 2*p*a+2*p^2*b
  let g := p^2*b
  have bn : b≠0 := by
    intro z
    obtain ⟨j,je⟩ := ph
    apply ordinary 2
    refine ⟨-j*h*(X 0+X 1),?_⟩
    dsimp [b,polar,Y] at z
    linear_combination z-h*(X 0+X 1)*je
  have gn : g≠0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) bn
  obtain ⟨an,cp,ir⟩ := form_data hp p3 ordinary point ph good
  obtain ⟨R,rn,bd⟩ := cubic_bound (e:=e) (f:=f) an gn cp ir
  refine ⟨R,rn,fun t s q qp ld small => ?_⟩
  have value : form (A X n p h) (B X p h) (C X p h) (p^2) t s=q :=
    mul_left_cancel₀ hp.ne_zero ((cubic point h t s).symm.trans ld)
  have eq : form 0 e f g t s=s*polar (direction X p h t s) X := by
    simp [form,e,f,g,a,b,polar,direction,Y]
    unfold total at point;linear_combination -s*t^2*point
  exact bd t s q (CubicCancellation.prime_parameters qp value) (value ▸ dvd_refl _) (eq ▸ dvd_mul_of_dvd_right small s)

private theorem square_aux {p q : ℕ} [Fact q.Prime] (qbig : 11≤q) (pn : (p:ZMod q)≠0)
    {P V : Vector} {N : ℤ} (lead : total V=(p:ℤ)*q) (normal : (p:ℤ)^4*N=
      9*(polar V P)^2-12*total V*polar P V) (non : ¬(q:ℤ)∣polar V P) :
    ∃ w : ℤ_[q], w^2=(N:ℤ_[q]) := by
  have kz : ((polar V P:ℤ):ZMod q)≠0 := fun bad => non ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 bad)
  have three : (3:ZMod q)≠0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 3 q).1 z
    have le := Nat.le_of_dvd (by decide : 0<3) d
    omega
  rw [lead] at normal
  have ne := congrArg (Int.castRingHom (ZMod q)) normal
  have zz : (p:ZMod q)^4*(N:ZMod q)=9*(polar V P:ZMod q)^2 := by simpa using ne
  apply square_lift qbig N (w:=3*(polar V P:ZMod q)/(p:ZMod q)^2) (div_ne_zero (mul_ne_zero three kz) (pow_ne_zero _ pn))
  field_simp [pn];linear_combination zz

/-- Every good plane through an ordinary split input has arbitrarily large
prime-cofactor directions where the same normalized discriminant is a square
in the integer rings at both p and q. -/
theorem both (analytic : TranslatedPrimeValues) {p : ℕ} (pp : p.Prime) (big : 3<p)
    (split : p%3=1) {X : Vector} {n h : ℤ} (ordinary : ∀ i, ¬(p:ℤ)∣X i)
    (point : total X=n*(p:ℤ)^3) (ph : (p:ℤ)∣h) (good : Good X h) (bound : ℕ) :
    letI : Fact p.Prime := ⟨pp⟩
    ∃ (q : ℕ) (qp : q.Prime) (t s r : ℤ), letI : Fact q.Prime := ⟨qp⟩
      let V := direction X p h t s
      let N := scaled X n p h t (t+s)
      max p bound<q ∧ total V=(p:ℤ)*q ∧ (∀ i, (p:ℤ)∣X i-r*V i) ∧
        (∃ w : ℤ_[p], w^2=(N:ℤ_[p])) ∧ (∃ w : ℤ_[q], w^2=(N:ℤ_[q])) ∧
        ((∃ w : ℤ, w^2=N) → IsSumOfThreeCubes n) := by
  let _ : Fact p.Prime := ⟨pp⟩
  have hp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using pp)
  have p3 : ¬(p:ℤ)∣3 := by exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) big)
  obtain ⟨R,rn,bs⟩ := reverse_polar_bound hp p3 ordinary point ph good
  obtain ⟨q,t,s,r,qp,gt,lead,align,plocal,finish⟩ := SplitLatticeLiftedPrimes.lifted analytic pp big
    split ordinary point ph good (max 11 (max bound R.natAbs))
  let _ : Fact q.Prime := ⟨qp⟩
  have pq : p<q := (le_max_left _ _).trans_lt gt
  have qbig : 11≤q := by omega
  have qr : R.natAbs<q := by omega
  have non : ¬(q:ℤ)∣polar (direction X p h t s) X := by
    intro d
    have req := Int.natAbs_dvd_natAbs.mpr (bs t s q qp lead d)
    have dd : q∣R.natAbs := by simpa using req
    exact (not_le_of_gt qr) (Nat.le_of_dvd (Int.natAbs_pos.mpr rn) dd)
  have pn : (p:ZMod q)≠0 := by
    intro z
    exact (Nat.not_dvd_of_pos_of_lt pp.pos pq) ((ZMod.natCast_eq_zero_iff p q).1 z)
  exact ⟨q,qp,t,s,r,by omega,lead,align,plocal,square_aux qbig pn lead (identity point h t s).symm non,finish⟩

end ThreeCubesResearch.SplitLatticeBothPrimes
