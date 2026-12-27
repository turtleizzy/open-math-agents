import Dec27CRSplitResidual

/-! Simple-root lifts preserving a prescribed residue class. -/

namespace ThreeCubesResearch.CRSplit

variable {p : ℕ} {a b m : ℤ}

theorem cp_cast (hp : p.Prime) (ha : (a:ZMod p)≠0) : IsCoprime (p:ℤ) a := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
  exact fun d => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
    (Int.natAbs_dvd_natAbs.mp (by simpa using d)))

theorem split_gt (hp : p.Prime) (hs : p%3=1) : 3<p := by
  have := hp.two_le
  omega

theorem lift_root (f g : ℤ → ℤ)
    (lin : ∀ x y : ℤ, ∃ u : ℤ, f (x+y)=f x+g x*y+y^2*u)
    (e : (p:ℤ)∣f a) (c : ∀ x : ℤ, x ≡ a [ZMOD p] → IsCoprime (p:ℤ) (g x))
    (k : ℕ) : ∃ x : ℤ, x ≡ a [ZMOD p] ∧ (p:ℤ)^(k+1)∣f x := by
  induction k with
  | zero => exact ⟨a,Int.ModEq.refl _,by simpa using e⟩
  | succ k ih =>
    obtain ⟨x,hx,q,hq⟩ := ih
    obtain ⟨u,v,he⟩ := c x hx
    let d := (p:ℤ)^(k+1)
    let y := -(d*v*q)
    obtain ⟨w,hw⟩ := lin x y
    have hy : (p:ℤ) ∣ y :=
      dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _)
    refine ⟨x+y,?_,u*q+(p:ℤ)^k*v^2*q^2*w,?_⟩
    · exact (show x+y ≡ x [ZMOD p] by
        apply Int.modEq_iff_dvd.mpr
        simpa using hy).trans hx
    change f x=d*q at hq
    rw [pow_succ _ (k+1)]
    change f (x+y)=d*p*(u*q+(p:ℤ)^k*v^2*q^2*w)
    have ed : d=(p:ℤ)^k*p := pow_succ _ _
    rw [hw]
    unfold y
    linear_combination hq-d*q*he+d*v^2*q^2*w*ed

theorem lift_square (hp : p.Prime) (hs : p%3=1) (ha : ¬(p:ℤ)∣a)
    (e : a^2 ≡ b [ZMOD p]) (k : ℕ) :
    ∃ t : ℤ, t ≡ a [ZMOD p] ∧ t^2 ≡ b [ZMOD (p:ℤ)^k] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht,hd⟩ := lift_root (fun x => x^2-b) (fun x => 2*x)
    (fun x y => ⟨1,by ring⟩) e.symm.dvd (by
      intro x hx
      apply cp_cast hp
      push_cast
      rw [(ZMod.intCast_eq_intCast_iff _ _ p).mpr hx]
      exact mul_ne_zero (prime_two_three hp (split_gt hp hs)).1 (cast_ne ha)) k
  exact ⟨t,ht,Int.ModEq.symm (Int.modEq_iff_dvd.mpr (dvd_trans (pow_dvd_pow _ (by omega)) hd))⟩

theorem lift_cubic (hp : p.Prime) (hs : p%3=1) (ha : (p:ℤ)∣m^2*a^3-3)
    (hb : (p:ℤ)∣b) (k : ℕ) :
    ∃ x : ℤ, x ≡ a [ZMOD p] ∧ (p:ℤ)^(k+1) ∣ m^2*x^3-3-b := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 := (prime_two_three hp (split_gt hp hs)).2
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ha
  push_cast at e
  have hm : (m:ZMod p)≠0 := by intro h;simp [h,h3] at e
  have hn : (a:ZMod p)≠0 := by intro h;simp [h,h3] at e
  refine lift_root (fun x => m^2*x^3-3-b) (fun x => 3*m^2*x^2)
    (fun x y => ⟨m^2*(3*x+y),by ring⟩) (dvd_sub ha hb) ?_ k
  intro x hx
  apply cp_cast hp
  push_cast
  rw [(ZMod.intCast_eq_intCast_iff _ _ p).mpr hx]
  exact mul_ne_zero (mul_ne_zero h3 (pow_ne_zero _ hm)) (pow_ne_zero _ hn)

theorem lift_three_square (hp : p.Prime) (hs : p%3=1) (ha : (a:ZMod p)≠0)
    (e : (p:ℤ)∣3*a^2-b) (k : ℕ) :
    ∃ t : ℤ, t ≡ a [ZMOD p] ∧ (p:ℤ)^(k+1) ∣ 3*t^2-b := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2,h3⟩ := prime_two_three hp (split_gt hp hs)
  refine lift_root (fun x => 3*x^2-b) (fun x => 2*3*x)
    (fun x y => ⟨3,by ring⟩) e ?_ k
  intro x hx
  apply cp_cast hp
  push_cast
  rw [(ZMod.intCast_eq_intCast_iff _ _ p).mpr hx]
  rw [show (6:ZMod p)=2*3 by ring]
  exact mul_ne_zero (mul_ne_zero h2 h3) ha

#print axioms lift_square
#print axioms lift_cubic
#print axioms lift_three_square

end ThreeCubesResearch.CRSplit
