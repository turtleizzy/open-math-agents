import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! A small, nonzero represented multiple of every positive integer. -/

namespace ThreeCubesResearch.Global63

private def Good (n : ℕ) : Prop :=
  ∃ x y z : ℤ, (n : ℤ) ∣ x^3+y^3+z^3 ∧ x^3+y^3+z^3 ≠ 0 ∧
    x^2 ≤ 36*(n : ℤ) ∧ y^2 ≤ 36*(n : ℤ) ∧ z^2 ≤ 36*(n : ℤ)

private lemma short_kernel {n : ℕ} {A : Type} [AddCommGroup A] [Fintype A]
    (h : Fintype.card A = n) (f : ℤ → ℤ → A)
    (hf : ∀ x y u v, f (x-u) (y-v) = f x y - f u v) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ f x y = 0 ∧ x^2 ≤ n ∧ y^2 ≤ n := by
  let g := fun i : Fin (n.sqrt+1) × Fin (n.sqrt+1) =>
    f (i.1.val : ℤ) (i.2.val : ℤ)
  have hc : Fintype.card A < Fintype.card (Fin (n.sqrt+1) × Fin (n.sqrt+1)) := by
    rw [h, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt n
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g hc
  have small (a b : Fin (n.sqrt+1)) : ((a.val:ℤ)-b.val)^2 ≤ n := by
    refine (sq_le_sq' (b := (n.sqrt:ℤ)) (by omega) (by omega)).trans ?_
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  refine ⟨(i.1.val:ℤ)-j.1.val,(i.2.val:ℤ)-j.2.val,?_,?_,small _ _,small _ _⟩
  · by_contra! H
    apply hij
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rw [hf, sub_eq_zero]
    exact he

private lemma root_choice (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ∃ r : ZMod p, 1+3*r^2=0 ∨ 5+3*r^2=0 ∨ -5+81*r^2=0 := by
  have h3 : (3:ZMod p) ≠ 0 := by
    change ((3:ℕ):ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.not_le_of_gt hp) (Nat.le_of_dvd (by decide) h)
  have cases : IsSquare (-3 : ZMod p) ∨ IsSquare (-15 : ZMod p) ∨
      IsSquare (5 : ZMod p) := by
    by_contra! H
    have a := quadraticChar_neg_one_iff_not_isSquare.mpr H.1
    have b := quadraticChar_neg_one_iff_not_isSquare.mpr H.2.1
    have c := quadraticChar_neg_one_iff_not_isSquare.mpr H.2.2
    rw [show (-15 : ZMod p) = -3*5 by ring, map_mul, a, c] at b
    norm_num at b
  rcases cases with ⟨s,hs⟩|⟨s,hs⟩|⟨s,hs⟩
  · refine ⟨s/3,Or.inl ?_⟩
    field_simp
    linear_combination -hs
  · refine ⟨s/3,Or.inr (Or.inl ?_)⟩
    field_simp
    linear_combination -hs
  · have h9 : (9:ZMod p) ≠ 0 := by
      rw [show (9:ZMod p) = 3*3 by ring]
      exact mul_ne_zero h3 h3
    refine ⟨s/9,Or.inr (Or.inr ?_)⟩
    field_simp
    linear_combination -81*hs

private lemma irrational_conic {u v : ℤ} (hu : u ≠ 0) : -5*u^2+81*v^2 ≠ 0 := by
  intro h
  have H : IsSquare ((5:ℕ):ℚ) := by
    refine ⟨9*(v:ℚ)/u,?_⟩
    have hn : (u:ℚ) ≠ 0 := by exact_mod_cast hu
    have he : -5*(u:ℚ)^2+81*v^2 = 0 := by exact_mod_cast h
    push_cast
    field_simp
    linear_combination -he
  obtain ⟨r,hr⟩ := Rat.isSquare_natCast_iff.mp H
  by_cases h : r ≤ 2
  · nlinarith
  · nlinarith

private lemma kill {d n : ℕ} {x : ℤ}
    (hd : n < d*d) (h : (d:ℤ) ∣ x) (hx : x^2 ≤ (n:ℤ)) : x = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
  rw [Int.natAbs_natCast]
  have H : x.natAbs*x.natAbs ≤ n := by
    have t := Int.natAbs_sq x
    rw [sq] at t
    exact_mod_cast t.le.trans hx
  exact lt_of_not_ge fun g => hd.not_ge ((Nat.mul_le_mul g g).trans H)

private lemma dominant (m p : ℕ) (hm : 0 < m) (hp : p.Prime) (hl : 3 < p)
    (hd : m*p < p*p) : Good (m*p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨r,hr⟩ := root_choice p hl
  let f := fun u v : ℤ => ((u:ZMod m),(v:ZMod p)-r*(u:ZMod p))
  have hf : ∀ x y u v, f (x-u) (y-v) = f x y - f u v := by
    intros
    ext <;> simp [f]; ring
  obtain ⟨u,v,hne,hf0,hu,hv⟩ := short_kernel (n := m*p)
    (by rw [Fintype.card_prod,ZMod.card,ZMod.card]) f hf
  have hmu : (m:ℤ) ∣ u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact congrArg Prod.fst hf0
  have hvp : (v:ZMod p) = r*(u:ZMod p) := sub_eq_zero.mp (congrArg Prod.snd hf0)
  have hnu : u ≠ 0 := by
    intro e
    apply hne.resolve_left (not_not.mpr e)
    apply kill hd _ hv
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hvp, e]
    simp
  have build (x y z t : ℤ) (he : x^3+y^3+z^3 = 2*u*t) (hn : t ≠ 0)
      (ht : (t:ZMod p) = 0)
      (hx : x^2 ≤ 36*((m*p:ℕ):ℤ)) (hy : y^2 ≤ 36*((m*p:ℕ):ℤ))
      (hz : z^2 ≤ 36*((m*p:ℕ):ℤ)) : Good (m*p) := by
    refine ⟨x,y,z,?_,?_,hx,hy,hz⟩
    · rw [he,Nat.cast_mul]
      exact mul_dvd_mul (dvd_mul_of_dvd_right hmu 2)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp ht)
    · rw [he]
      exact mul_ne_zero (mul_ne_zero (by decide) hnu) hn
  have hpos := sq_pos_of_ne_zero hnu
  have hw := sq_nonneg (u-v)
  have hs := sq_nonneg (u+v)
  rcases hr with h|h|h
  · refine build (u+v) (u-v) 0 (u^2+3*v^2) (by ring) (by nlinarith) ?_
      (by nlinarith) (by nlinarith) (by nlinarith)
    push_cast
    rw [hvp]
    linear_combination (u:ZMod p)^2*h
  · refine build (u+v) (u-v) (2*u) (5*u^2+3*v^2) (by ring) (by nlinarith) ?_
      (by nlinarith) (by nlinarith) (by nlinarith)
    push_cast
    rw [hvp]
    linear_combination (u:ZMod p)^2*h
  · refine build (3*(u+v)) (3*(u-v)) (-4*u) (-5*u^2+81*v^2) (by ring)
      (irrational_conic hnu) ?_ (by nlinarith) (by nlinarith) (by nlinarith)
    push_cast
    rw [hvp]
    linear_combination (u:ZMod p)^2*h

private lemma pair_kill {a b c n : ℕ} (he : n=a*b*c) (hs : Squarefree n)
    (hn : 0 < n) (hc : c*c < n) {x : ℤ}
    (ha : (a:ℤ) ∣ x) (hb : (b:ℤ) ∣ x) (hx : x^2 ≤ (n:ℤ)) : x = 0 := by
  rw [he] at hs hc hn
  have hd := Nat.coprime_of_squarefree_mul (Nat.squarefree_mul_iff.mp hs).2.1
  have hm : ((a*b:ℕ):ℤ) ∣ x := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    apply hd.mul_dvd_of_dvd_of_dvd
    · simpa only [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] using ha
    · simpa only [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] using hb
  have hl : c < a*b := Nat.lt_of_mul_lt_mul_right hc
  have hp : 0 < a*b := Nat.pos_of_mul_pos_right hn
  exact kill (by rw [he]; exact Nat.mul_lt_mul_of_pos_left hl hp) hm hx

private lemma balanced {a b c n : ℕ} (he : n=a*b*c) (hs : Squarefree n)
    (hn : 0 < n) (ha : a*a < n) (hb : b*b < n) (hc : c*c < n) : Good n := by
  let : NeZero a := ⟨by intro e; simp [e] at he; omega⟩
  let : NeZero b := ⟨by intro e; simp [e] at he; omega⟩
  let : NeZero c := ⟨by intro e; simp [e] at he; omega⟩
  let f := fun x y : ℤ => ((x:ZMod a),(y:ZMod b),((x+y:ℤ):ZMod c))
  have hf : ∀ x y u v, f (x-u) (y-v) = f x y - f u v := by
    intros
    ext <;> simp [f]; ring
  obtain ⟨x,y,hne,hf0,hx,hy⟩ := short_kernel (n := n)
    (by rw [Fintype.card_prod,Fintype.card_prod,ZMod.card,ZMod.card,ZMod.card,
      ← Nat.mul_assoc,← he]) f hf
  have hax := (ZMod.intCast_zmod_eq_zero_iff_dvd x a).mp (congrArg Prod.fst hf0)
  have hby := (ZMod.intCast_zmod_eq_zero_iff_dvd y b).mp (congrArg Prod.fst
    (congrArg Prod.snd hf0))
  have hcs := (ZMod.intCast_zmod_eq_zero_iff_dvd (x+y) c).mp (congrArg Prod.snd
    (congrArg Prod.snd hf0))
  have hnx : x ≠ 0 := by
    intro e
    apply hne.resolve_left (not_not.mpr e)
    exact pair_kill (a:=b) (b:=c) (by rw [he]; ring) hs hn ha hby
      (by simpa [e] using hcs) hy
  have hny : y ≠ 0 := by
    intro e
    exact hnx (pair_kill (a:=a) (b:=c) (by rw [he]; ring) hs hn hb hax
      (by simpa [e] using hcs) hx)
  have hns : x+y ≠ 0 := by
    intro e
    have eq : y = -x := by omega
    exact hnx (pair_kill he hs hn hc hax (by simpa [eq] using hby) hx)
  have ht : x^3 + y^3 + (-(x+y))^3 = -3*(x*y*(x+y)) := by ring
  refine ⟨x,y,-(x+y),?_,?_,by linarith,by linarith,by nlinarith [sq_nonneg (x-y)]⟩
  · rw [ht,he]
    push_cast
    exact dvd_mul_of_dvd_right (mul_dvd_mul (mul_dvd_mul hax hby) hcs) _
  · rw [ht]
    exact mul_ne_zero (by decide) (mul_ne_zero (mul_ne_zero hnx hny) hns)


private lemma reduce_square {p m : ℕ} (hp : 0 < p) (h : Good m) : Good (p*p*m) := by
  obtain ⟨x,y,z,hd,hn,hx,hy,hz⟩ := h
  have he : ((p:ℤ)*x)^3+(p*y)^3+(p*z)^3=(p:ℤ)^3*(x^3+y^3+z^3) := by ring
  refine ⟨p*x,p*y,p*z,?_,?_,?_,?_,?_⟩
  · rw [he]
    push_cast
    exact mul_dvd_mul (by exact ⟨p,by ring⟩) hd
  · rw [he]
    exact mul_ne_zero (by positivity) hn
  · push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (p:ℤ))]
  · push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg (p:ℤ))]
  · push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg (p:ℤ))]

private lemma all_good (n : ℕ) (hn : 0 < n) : Good n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsm : n ≤ 36
    · have h : 0 < (n:ℤ) := by exact_mod_cast hn
      have b : (n:ℤ) ≤ 36 := by exact_mod_cast hsm
      refine ⟨n,0,0,?_,?_,by nlinarith,by nlinarith,by nlinarith⟩
      · exact ⟨(n:ℤ)^2,by ring⟩
      · simp [hn.ne']
    by_cases hd : ∃ p : ℕ, 1 < p ∧ p*p ∣ n
    · obtain ⟨p,hp,m,rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      have ht : m < p*p*m := by
        have h : 1 < p*p := by nlinarith
        simpa using Nat.mul_lt_mul_of_pos_right h hm
      exact reduce_square (by omega) (ih _ ht hm)
    have hs : Squarefree n := by
      rw [Nat.squarefree_iff_prime_squarefree]
      exact fun p hp h => hd ⟨p,hp.one_lt,h⟩
    have strict (d : ℕ) (h : d ≤ n.sqrt) : d*d < n := by
      refine lt_of_le_of_ne (Nat.le_sqrt.mp h) ?_
      intro e
      have hl : 1 < d := by nlinarith
      exact hd ⟨d,hl,dvd_of_eq e⟩
    let a := Nat.findGreatest (fun d => d ∣ n) n.sqrt
    have hl : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    have ha : 1 ≤ a := Nat.le_findGreatest hl (one_dvd _)
    have ha' : a*a < n := strict a (Nat.findGreatest_le _)
    have hdv : a ∣ n := Nat.findGreatest_spec (P := fun d => d ∣ n) hl (one_dvd _)
    obtain ⟨m,hm⟩ := hdv
    have hm' : m ≠ 1 := by rintro rfl; nlinarith
    obtain ⟨p,hp,b,hb⟩ := Nat.exists_prime_and_dvd hm'
    have he : n = a*b*p := by rw [hm,hb]; ring
    by_cases hdom : n.sqrt < p
    · have hh := Nat.sqrt_lt.mp hdom
      have hp3 : 3 < p := by nlinarith
      rw [he] at hn hh ⊢
      exact dominant (a*b) p (Nat.pos_of_mul_pos_right hn) hp hp3 hh
    have hb' : b ≤ n.sqrt := by
      have hg : n.sqrt < a*p := by
        apply lt_of_not_ge
        intro h
        have hx : a < a*p := by nlinarith [hp.one_lt]
        exact Nat.findGreatest_is_greatest (P := fun d => d ∣ n) hx h ⟨b,by rw [he]; ring⟩
      have hgt := Nat.sqrt_lt.mp hg
      have hpos : 0 < a*p := by omega
      have he' : n = b*(a*p) := by rw [he]; ring
      have hlt : b < a*p := Nat.lt_of_mul_lt_mul_right (by rw [← he']; exact hgt)
      have : b*b < n := by
        rw [he']
        exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_mul_pos_right (he' ▸ hn))
      exact Nat.le_sqrt.mpr this.le
    exact balanced he hs hn ha' (strict _ hb') (strict _ (not_lt.mp hdom))


private lemma good_result {n : ℕ} (hn : 0 < n) (h : Good n) :
    ∃ t x y z : ℤ, 0 < t ∧ t^2 ≤ 648^2*(n:ℤ) ∧ x^3+y^3+z^3=n*t ∧
      x^2 ≤ 36*(n:ℤ) ∧ y^2 ≤ 36*(n:ℤ) ∧ z^2 ≤ 36*(n:ℤ) := by
  obtain ⟨x,y,z,⟨t,ht⟩,hne,hx,hy,hz⟩ := h
  have h0 : t ≠ 0 := by intro e; exact hne (by rw [ht,e,mul_zero])
  have bound (u : ℤ) (hu : u^2 ≤ 36*(n:ℤ)) :
      (u^3)^2 ≤ (36*(n:ℤ))^3 := by
    rw [← pow_mul,show 3*2 = 2*3 by decide,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hu _
  have ht2 : t^2 ≤ 648^2*(n:ℤ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℤ)^2 by positivity)
    rw [← mul_pow, ← ht]
    nlinarith only [bound x hx, bound y hy, bound z hz, sq_nonneg (x^3-y^3),
      sq_nonneg (y^3-z^3), sq_nonneg (z^3-x^3)]
  rcases h0.lt_or_gt with h|h
  · exact ⟨-t,-x,-y,-z,by omega,by simpa using ht2,by linear_combination -ht,
      by simpa using hx,by simpa using hy,by simpa using hz⟩
  · exact ⟨t,x,y,z,h,ht2,ht,hx,hy,hz⟩

/-- Every nonzero integer has a nonzero represented multiple with a positive
multiplier at most 648 times the square root of its absolute value. -/
theorem small_multiple (n : ℤ) (hn : n ≠ 0) :
    ∃ t x y z : ℤ, 0 < t ∧ t^2 ≤ 648^2*|n| ∧ x^3+y^3+z^3=n*t ∧
      x^2 ≤ 36*|n| ∧ y^2 ≤ 36*|n| ∧ z^2 ≤ 36*|n| := by
  have hp : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  obtain ⟨t,x,y,z,ht,hb,he,hx,hy,hz⟩ := good_result hp (all_good _ hp)
  rw [Int.natCast_natAbs] at hb he hx hy hz
  rcases hn.lt_or_gt with h|h
  · rw [abs_of_neg h] at he
    exact ⟨t,-x,-y,-z,ht,hb,by linear_combination -he,
      by simpa using hx,by simpa using hy,by simpa using hz⟩
  · rw [abs_of_pos h] at he
    exact ⟨t,x,y,z,ht,hb,he,hx,hy,hz⟩

#print axioms small_multiple
end ThreeCubesResearch.Global63
