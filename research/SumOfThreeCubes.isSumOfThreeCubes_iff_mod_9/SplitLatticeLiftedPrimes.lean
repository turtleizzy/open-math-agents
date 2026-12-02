import SplitLatticeLocalSquare

/-! Prime leading cofactors and a genuine p-adic square can be attained
simultaneously on each good plane through an ordinary split input. -/

namespace ThreeCubesResearch.SplitLatticeLiftedPrimes

open IntegralSecant SplitLatticeQuadratic SplitLatticePrimeDirections SplitLatticeLocalSquare
open PrimeDenominatorForms PrimeDenominatorClasses SumOfThreeCubes

private theorem no_fixed {p : ℕ} (pp : p.Prime) (a b c T S : ℤ)
    (unit : ((form a b c ((p:ℤ)^2) T S:ℤ):ZMod p)≠0) (l : ℕ) (lp : l.Prime) :
    ∃ x y : ℤ, ¬(l:ℤ)∣form a b c ((p:ℤ)^2) (T+p*x) (S+p*y) := by
  by_cases same : l=p
  · subst l
    exact ⟨0,0,by simpa using fun d => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d)⟩
  let : Fact l.Prime := ⟨lp⟩
  have punit : (p:ZMod l)≠0 := by
    intro h
    exact same ((Nat.prime_dvd_prime_iff_eq lp pp).1 ((ZMod.natCast_eq_zero_iff p l).1 h))
  let x : ℤ := ((-T:ZMod l)/(p:ZMod l)).val
  let y : ℤ := ((1-(S:ZMod l))/(p:ZMod l)).val
  have xe : ((T+p*x:ℤ):ZMod l)=0 := by simp [x,punit,mul_comm (p:ZMod l)]
  have ye : ((S+p*y:ℤ):ZMod l)=1 := by simp [y,punit,mul_comm (p:ZMod l)]
  refine ⟨x,y,?_⟩
  intro div
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 div
  simp only [form,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at h xe ye
  simp [xe,ye,punit] at h

private theorem large {p : ℕ} (pp : p.Prime) (big : 3<p) (split : p%3=1)
    {X : Vector} {n : ℤ} (ordinary : ∀ i, ¬(p:ℤ)∣X i) (point : total X=n*(p:ℤ)^3) : 11≤p := by
  by_contra! small
  have eq : p=7 := by interval_cases p <;> first | rfl | contradiction
  subst p
  have ee := congrArg (Int.castRingHom (ZMod 7)) point
  have res : (X 0:ZMod 7)^3+(X 1:ZMod 7)^3+(X 2:ZMod 7)^3=0 := by
    simpa [total,show (343:ZMod 7)=0 by decide] using ee
  have bad : ∀ x y z : ZMod 7, x^3+y^3+z^3=0 → x=0 ∨ y=0 ∨ z=0 := by decide +kernel
  rcases bad _ _ _ res with h|h|h
  · exact ordinary 0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 h)
  · exact ordinary 1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 h)
  · exact ordinary 2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 h)

/-- For every ordinary split input, and separately on every good plane, the
prime-cofactor search can require its normalized polar discriminant to be
a p-adic integer square. An integer square still suffices to descend. -/
theorem lifted (analytic : TranslatedPrimeValues) {p : ℕ} (pp : p.Prime) (big : 3<p)
    (split : p%3=1) {X : Vector} {n h : ℤ} (ordinary : ∀ i, ¬(p:ℤ)∣X i)
    (point : total X=n*(p:ℤ)^3) (ph : (p:ℤ)∣h) (good : Good X h) (bound : ℕ) :
    letI : Fact p.Prime := ⟨pp⟩
    ∃ (q : ℕ) (t s r : ℤ), let V := direction X p h t s
      let N := scaled X n p h t (t+s)
      q.Prime ∧ max p bound<q ∧ total V=(p:ℤ)*q ∧ (∀ i, (p:ℤ)∣X i-r*V i) ∧
        (∃ w : ℤ_[p], w^2=(N:ℤ_[p])) ∧ ((∃ w : ℤ, w^2=N) → IsSumOfThreeCubes n) := by
  let _ : Fact p.Prime := ⟨pp⟩
  have hp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using pp)
  have p3 : ¬(p:ℤ)∣3 := by exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) big)
  have range := large pp big split ordinary point
  obtain ⟨An,cp,irr⟩ := form_data hp p3 ordinary point ph good
  obtain ⟨T,S,w,wn,res⟩ := choose_residue range split n h ph (ordinary 2)
  let i : ℤ := T.val
  let j : ℤ := S.val
  have ti : (i:ZMod p)=T := by simp [i]
  have sj : (j:ZMod p)=S := by simp [j]
  obtain ⟨q,x,y,qp,gt,primeval⟩ := analytic (A X n p h) (B X p h) (C X p h) ((p:ℤ)^2)
    An cp irr p i j pp.ne_zero (no_fixed pp _ _ _ i j (res i j ti sj).2) (max p bound)
  let t := i+p*x
  let s := j+p*y
  let V := direction X p h t s
  have t0 : (t:ZMod p)=T := by simp [t,ti]
  have s0 : (s:ZMod p)=S := by simp [s,sj]
  have value : form (A X n p h) (B X p h) (C X p h) ((p:ℤ)^2) t s=q := primeval
  have pn : ¬(p:ℤ)∣(q:ℤ) := by
    have ne : p≠q := ne_of_lt ((le_max_left _ _).trans_lt gt)
    exact_mod_cast (show ¬p∣q from fun d => ne ((Nat.prime_dvd_prime_iff_eq pp qp).1 d))
  have tunit : ¬(p:ℤ)∣t := by
    rintro ⟨k,tk⟩
    apply pn
    rw [←value,tk]
    exact ⟨A X n p h*p^2*k^3+B X p h*p*k^2*s+C X p h*k*s^2+p*s^3,by unfold form;ring⟩
  obtain ⟨u,r,bez⟩ := hp.coprime_iff_not_dvd.2 tunit
  have lead : total V=(p:ℤ)*q := (cubic point h t s).trans (by rw [value])
  have align (k : Fin 3) : (p:ℤ)∣X k-r*V k := by
    refine ⟨u*X k-r*(t+s)*Y h k,?_⟩
    dsimp [V,direction];linear_combination -X k*bez
  refine ⟨q,t,s,r,qp,gt,lead,align,square_lift range _ wn (res t s t0 s0).1,?_⟩
  rintro ⟨w,ws⟩
  have raw := identity point h t s
  rw [←ws] at raw
  exact SplitLatticePrimeCofactor.cancel_from_residues hp
    (Int.prime_iff_natAbs_prime.2 (by simpa using qp)) 0 (ordinary 0) point lead align raw

end ThreeCubesResearch.SplitLatticeLiftedPrimes
