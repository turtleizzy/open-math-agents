import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Local images of the integral split-resolvent family at two and three.
At two every value occurs. At three the primitive values are precisely
the six residues ±1, ±2, ±3 modulo nine. Scaling both coordinates by three
accounts for all further values. The final theorem identifies the exact
residue of a fixed first coordinate on a hard target. -/
namespace ThreeCubesResearch.MixedResolventSmallPlaces
open Polynomial

def f {K : Type*} [CommRing K] (m u k : K) : K :=
  m^3+(2*u+m*k)*(u-m*k)*(u+2*m*k)

def Rep (p : ℕ) [Fact p.Prime] (n : ℤ_[p]) : Prop := ∃ m u k : ℤ_[p], f m u k=n

def good (z : ZMod 9) : Prop := z=1 ∨ z=2 ∨ z=3 ∨ z=6 ∨ z=7 ∨ z=8

noncomputable def red9 : ℤ_[3] →+* ZMod 9 := PadicInt.toZModPow 2

theorem homogeneous {K : Type*} [CommRing K] (a m u k : K) :
    f (a*m) (a*u) k=a^3*f m u k := by unfold f;ring

theorem scale_three {K : Type*} [CommRing K] (m u k : K) :
    f (3*m) (3*u) k=27*f m u k := by rw [homogeneous];ring

private theorem red_zero {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) :
    PadicInt.toZMod a=0 ↔ (p:ℤ_[p])∣a := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]

private theorem simple {p : ℕ} [Fact p.Prime] (F : Polynomial ℤ_[p]) (a : ℤ_[p])
    (h : PadicInt.toZMod (F.aeval a)=0)
    (d : PadicInt.toZMod (F.derivative.aeval a)≠0) : ∃ t : ℤ_[p], F.aeval t=0 := by
  have v := (PadicInt.norm_lt_one_iff_dvd _).2 ((red_zero _).1 h)
  have u : ‖F.derivative.aeval a‖=1 := le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt
    (fun z => d ((red_zero _).2 ((PadicInt.norm_lt_one_iff_dvd _).1 z))))
  obtain ⟨t,e,_⟩ := hensels_lemma (F:=F) (a:=a) (by simpa only [u,one_pow] using v)
  exact ⟨t,e⟩

/-- On the ball x = 1 + 3t, divide the shifted cubic by nine to obtain
a polynomial with derivative s modulo three. -/
private theorem cube_coset (s c : ℤ_[3]) (hs : PadicInt.toZMod s≠0) :
    ∃ x : ℤ_[3], s*x^3=s+9*c := by
  let F : Polynomial ℤ_[3] := C s*(X+3*X^2+3*X^3)-C c
  let a : ℤ_[3] := ((PadicInt.toZMod c / PadicInt.toZMod s).val : ℕ)
  have ha : PadicInt.toZMod a=PadicInt.toZMod c / PadicInt.toZMod s := by simp [a]
  have ev : F.aeval a=s*(a+3*a^2+3*a^3)-c := by simp [F]
  have de : F.derivative.aeval a=s*(1+6*a+9*a^2) := by
    simp [F,derivative_mul,derivative_sub,derivative_pow]
    ring_nf;simp
  obtain ⟨t,ht⟩ := simple F a (by
    rw [ev];simp [map_ofNat,ha,show (3:ZMod 3)=0 by decide];field_simp;ring)
    (by rw [de];simpa [map_ofNat,show (6:ZMod 3)=0 by decide,show (9:ZMod 3)=0 by decide] using hs)
  refine ⟨1+3*t,?_⟩
  simp [F] at ht
  linear_combination 9*ht

private theorem nine_dvd (x : ℤ_[3]) : red9 x=0 ↔ (9:ℤ_[3])∣x := by
  rw [red9,←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  norm_num

private theorem pos_rep (n : ℤ_[3]) (hn : red9 n=1 ∨ red9 n=2 ∨ red9 n=3) : Rep 3 n := by
  rcases hn with h|h|h
  · obtain ⟨c,hc⟩ := (nine_dvd (n-1)).1 (by simp [h])
    obtain ⟨x,hx⟩ := cube_coset 1 c (by simp)
    refine ⟨x,0,0,?_⟩
    unfold f;linear_combination hx-hc
  · obtain ⟨c,hc⟩ := (nine_dvd (n-2)).1 (by simp [map_ofNat,h])
    obtain ⟨x,hx⟩ := cube_coset 2 c (by rw [map_ofNat];decide)
    refine ⟨0,x,0,?_⟩
    unfold f;linear_combination hx-hc
  · obtain ⟨c,hc⟩ := (nine_dvd (n-3)).1 (by simp [map_ofNat,h])
    obtain ⟨x,hx⟩ := cube_coset 1 c (by simp)
    refine ⟨x,1,0,?_⟩
    unfold f;linear_combination hx-hc

theorem at_three_good {n : ℤ_[3]} (h : good (red9 n)) : Rep 3 n := by
  rcases h with h|h|h|h|h|h
  · exact pos_rep n (Or.inl h)
  · exact pos_rep n (Or.inr (Or.inl h))
  · exact pos_rep n (Or.inr (Or.inr h))
  all_goals
    obtain ⟨m,u,k,e⟩ := pos_rep (-n) (by rw [map_neg,h];decide)
    exact ⟨-m,-u,k,by unfold f at e ⊢;linear_combination -e⟩

private theorem finite_primitive : ∀ m u k : ZMod 9,
    good (f m u k) ∨ (3*m=0 ∧ 3*u=0) := by
  unfold good f
  decide +kernel

private theorem three_of_three (m : ℤ_[3]) (h : 3*red9 m=0) : (3:ℤ_[3])∣m := by
  obtain ⟨b,eq⟩ := (nine_dvd (3*m)).1 (by simpa [map_ofNat] using h)
  exact ⟨b,mul_left_cancel₀ (by norm_num : (3:ℤ_[3])≠0) (by linear_combination eq)⟩

theorem primitive_value {m u k : ℤ_[3]} (h : ¬(3:ℤ_[3])∣m ∨ ¬(3:ℤ_[3])∣u) :
    good (red9 (f m u k)) := by
  rcases finite_primitive (red9 m) (red9 u) (red9 k) with e|⟨hm,hu⟩
  · simpa [map_ofNat,f] using e
  · rcases h with h|h
    · exact False.elim (h (three_of_three m hm))
    · exact False.elim (h (three_of_three u hu))

theorem primitive_at_three_iff (n : ℤ_[3]) :
    (∃ m u k : ℤ_[3], f m u k=n ∧ (¬(3:ℤ_[3])∣m ∨ ¬(3:ℤ_[3])∣u)) ↔ good (red9 n) := by
  constructor
  · rintro ⟨m,u,k,rfl,h⟩
    exact primitive_value h
  intro h
  obtain ⟨m,u,k,e⟩ := at_three_good h
  refine ⟨m,u,k,e,?_⟩
  by_contra! p
  obtain ⟨M,hM⟩ := p.1
  obtain ⟨U,hU⟩ := p.2
  have z : red9 n=0 := (nine_dvd n).2 ⟨3*f M U k,by
    rw [←e,hM,hU,scale_three];ring⟩
  rw [z] at h
  exact (show ¬good 0 by unfold good;decide) h

/-- Divide both coordinates by three until one is a unit. -/
theorem at_three_iff (n : ℤ_[3]) : Rep 3 n ↔ n=0 ∨
    ∃ (j : ℕ) (b : ℤ_[3]), n=27^j*b ∧ good (red9 b) := by
  constructor
  · intro rep
    generalize he : n.valuation=l
    induction l using Nat.strong_induction_on generalizing n with
    | h l ih =>
      by_cases nz : n=0
      · exact Or.inl nz
      obtain ⟨m,u,k,e⟩ := rep
      rcases finite_primitive (red9 m) (red9 u) (red9 k) with g|⟨hm,hu⟩
      · exact Or.inr ⟨0,n,by simp,by simpa [map_ofNat,←e,f] using g⟩
      obtain ⟨M,hM⟩ := three_of_three m hm
      obtain ⟨U,hU⟩ := three_of_three u hu
      let N := f M U k
      have hn : n=27*N := by rwa [hM,hU,scale_three,eq_comm] at e
      have nn : N≠0 := fun z => nz (by simp [hn,z])
      have v : n.valuation = 3+N.valuation := by
        rw [hn,show (27:ℤ_[3])=3^3 by norm_num]
        exact PadicInt.valuation_p_pow_mul 3 N nn
      have out := ih N.valuation (by omega) N ⟨M,U,k,rfl⟩ rfl
      rcases out with z|⟨j,b,hb,hg⟩
      · exact False.elim (nn z)
      · exact Or.inr ⟨j+1,b,by rw [hn,hb,pow_succ];ring,hg⟩
  · rintro (rfl|⟨j,b,rfl,g⟩)
    · exact ⟨0,0,0,by simp [f]⟩
    obtain ⟨m,u,k,e⟩ := at_three_good g
    exact ⟨3^j*m,3^j*u,k,by rw [homogeneous,e,←pow_mul,show j*3=3*j by omega,pow_mul];norm_num⟩

theorem at_three_hard (n : ℤ) (h : n%9=3 ∨ n%9=6) : Rep 3 n := by
  apply at_three_good
  rw [map_intCast]
  have hc : ((n%9 : ℤ):ZMod 9)=(n:ZMod 9) := by exact ZMod.intCast_mod n 9
  rcases h with h|h <;> rw [h] at hc
  · exact Or.inr (Or.inr (Or.inl (by simpa using hc.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using hc.symm))))

theorem fixed_two_odd {n m : ℤ_[2]} (hn : PadicInt.toZMod n=1)
    (hm : PadicInt.toZMod m=1) : ∃ u : ℤ_[2], f m u 1=n := by
  let F : Polynomial ℤ_[2] := 2*X^3+C (3*m)*X^2-C (3*m^2)*X-C (m^3+n)
  have ev : (F.aeval 0 : ℤ_[2])= -(m^3+n) := by simp [F]
  have de : (F.derivative.aeval 0 : ℤ_[2])= -(3*m^2) := by
    simp [F,derivative_sub,derivative_mul,derivative_pow]
  obtain ⟨u,hu⟩ := simple F 0 (by rw [ev,map_neg,map_add,map_pow,hm,hn];decide)
    (by rw [de,map_neg,map_mul,map_ofNat,map_pow,hm];decide)
  refine ⟨u,?_⟩
  simp [F] at hu
  unfold f
  linear_combination hu

theorem fixed_two_even (n q : ℤ_[2]) (hn : PadicInt.toZMod n=0)
    (hq : PadicInt.toZMod q=1) : ∃ k : ℤ_[2], f (2*q) 1 k=n := by
  obtain ⟨N,hN⟩ := (red_zero n).1 hn
  let F : Polynomial ℤ_[2] := C (4*q^3+1)+C (3*q)*X-C (6*q^2)*X^2-
    C (8*q^3)*X^3-C N
  let a := N-1
  have ev : F.aeval a=4*q^3+1+3*q*a-6*q^2*a^2-8*q^3*a^3-N := by simp [F]
  have de : F.derivative.aeval a=3*q-12*q^2*a-24*q^3*a^2 := by
    simp [F,derivative_sub,derivative_mul,derivative_pow];ring
  obtain ⟨k,hk⟩ := simple F a (by
    rw [ev];simp [map_ofNat,a,hq,show (3:ZMod 2)=1 by decide,show (4:ZMod 2)=0 by decide,
      show (6:ZMod 2)=0 by decide,show (8:ZMod 2)=0 by decide])
    (by rw [de];simp [map_ofNat,hq,show (3:ZMod 2)=1 by decide,show (12:ZMod 2)=0 by decide,
      show (24:ZMod 2)=0 by decide])
  refine ⟨k,?_⟩
  simp [F] at hk
  unfold f
  linear_combination 2*hk-hN

theorem at_two (n : ℤ_[2]) : Rep 2 n := by
  have choices : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide
  rcases choices (PadicInt.toZMod n) with hn|hn
  · obtain ⟨k,e⟩ := fixed_two_even n 1 hn (by simp)
    exact ⟨2*1,1,k,e⟩
  · obtain ⟨u,e⟩ := fixed_two_odd hn (m:=1) (by simp)
    exact ⟨1,u,1,e⟩

private theorem fixed_three_pos {n m : ℤ_[3]} (hn : red9 n=3) (hm : PadicInt.toZMod m=1) :
    ∃ u : ℤ_[3], f m u 0=n := by
  obtain ⟨t,ht⟩ := (red_zero (m-1)).1 (by simp [hm])
  have M : m=1+3*t := by linear_combination ht
  have hd : (9:ℤ_[3])∣m^3-1 := ⟨t+3*t^2+3*t^3,by rw [M];ring⟩
  have em : red9 (m^3)=1 := by simpa [sub_eq_zero] using (nine_dvd _).2 hd
  obtain ⟨c,hc⟩ := (nine_dvd (n-m^3-2)).1
    (by rw [map_sub,map_sub,hn,em,map_ofNat];decide)
  obtain ⟨u,hu⟩ := cube_coset 2 c (by rw [map_ofNat];decide)
  refine ⟨u,?_⟩
  unfold f
  linear_combination hu-hc

theorem fixed_three_hard {n m : ℤ_[3]}
    (h : (red9 n=3 ∧ PadicInt.toZMod m=1) ∨ (red9 n=6 ∧ PadicInt.toZMod m= -1)) :
    ∃ u : ℤ_[3], f m u 0=n := by
  rcases h with ⟨hn,hm⟩|⟨hn,hm⟩
  · exact fixed_three_pos hn hm
  obtain ⟨u,hu⟩ := fixed_three_pos (n:= -n) (m:= -m)
    (by rw [map_neg,hn];decide) (by simp [hm])
  exact ⟨-u,by unfold f at hu ⊢;linear_combination -hu⟩

private theorem fixed_signed_table : ∀ m u k : ZMod 9,
    (f m u k=3 → 3*(m-1)=0) ∧ (f m u k=6 → 3*(m+1)=0) := by
  unfold f
  decide +kernel

theorem fixed_three_hard_iff {n m : ℤ_[3]} (hn : red9 n=3 ∨ red9 n=6) :
    (∃ u k : ℤ_[3], f m u k=n) ↔
      (red9 n=3 ∧ PadicInt.toZMod m=1) ∨ (red9 n=6 ∧ PadicInt.toZMod m= -1) := by
  constructor
  · rintro ⟨u,k,e⟩
    have v : f (red9 m) (red9 u) (red9 k)=red9 n := by
      simpa [f,map_ofNat] using congrArg red9 e
    have t := fixed_signed_table (red9 m) (red9 u) (red9 k)
    rcases hn with hn|hn
    · left
      have w : 3*red9 (m-1)=0 := by simpa using t.1 (v.trans hn)
      have z := (red_zero (m-1)).2 (three_of_three (m-1) w)
      exact ⟨hn,by simpa [sub_eq_zero] using z⟩
    · right
      have w : 3*red9 (m+1)=0 := by simpa using t.2 (v.trans hn)
      have z := (red_zero (m+1)).2 (three_of_three (m+1) w)
      exact ⟨hn,eq_neg_of_add_eq_zero_left (by simpa using z)⟩
  · intro h
    obtain ⟨u,e⟩ := fixed_three_hard h
    exact ⟨u,0,e⟩

end ThreeCubesResearch.MixedResolventSmallPlaces
