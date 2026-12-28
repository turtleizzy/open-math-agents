import Dec27GEOrbitConic
import Dec27GEOrbitScale

/-! Intersect the cubic image with the first coordinates of a Mordell
equation, excluding three parameter classes and zero second coordinates. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit
open Finset

variable {q : ℕ} [Fact q.Prime] {L c x : ZMod q}

private theorem critical {a : ZMod q} (h : shift L a=x) (e : 3*a^2=1) :
    27*(x-L)^2=4 := by
  unfold shift at h
  have l : 3*(x-L)=2*a := by linear_combination -3*h-a*e
  linear_combination 3*(3*(x-L)+2*a)*l+4*e

private theorem double (h : hits (shift L) x=2) : 27*(x-L)^2=4 := by
  rw [hits_card] at h
  obtain ⟨a,b,ne,pair⟩ := card_eq_two.mp (show
      (univ.filter (fun t => shift L t=x)).card=2 by omega)
  have test (u : ZMod q) : shift L u=x ↔ u=a ∨ u=b := by
    simpa using (show u ∈ univ.filter (fun t => shift L t=x) ↔ u ∈ ({a,b}:Finset (ZMod q))
      from by rw [pair])
  have ha := (test a).mpr (Or.inl rfl)
  have hb := (test b).mpr (Or.inr rfl)
  have m : a^2+a*b+b^2=1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a-b)*(a^2+a*b+b^2-1)=0 by
      unfold shift at ha hb;linear_combination hb-ha)).resolve_left (sub_ne_zero.mpr ne)
  have third : shift L (-a-b)=x := by
    unfold shift at ha ⊢
    linear_combination ha+(2*a+b)*m
  rcases (test _).mp third with e|e
  · exact critical ha (by rw [show b= -2*a by linear_combination -e] at m;linear_combination m)
  exact critical hb (by rw [show a= -2*b by linear_combination -e] at m;linear_combination m)

private def ban (L x : ZMod q) : ℤ :=
  ∑ a, if shift L a=x then (if a^3= -1 then 1 else 0) else 0

private def B (L x : ZMod q) : ℤ := if 27*(x-L)^2=4 then 1 else 0
private def C (c x : ZMod q) : ℤ := if 4*x^3=c then 1 else 0

private theorem bound_B (hq : 5≤q) (L : ZMod q) : (∑ x, B L x) ≤ 2 := by
  have n3 : (3:ZMod q)≠0 := by simpa using small hq 3 (by decide) (by decide)
  have n : (27:ZMod q)≠0 := by rw [show (27:ZMod q)=3^3 by ring];exact pow_ne_zero _ n3
  rw [←Equiv.sum_comp (Equiv.addRight L) (B L)]
  have e (t : ZMod q) : B L ((Equiv.addRight L) t)=
      if t^2=4/27 then (1:ℤ) else 0 := by
    have v : 27*t^2=4 ↔ t^2=4/27 := by rw [eq_div_iff n,mul_comm]
    simp [B,v]
  simp_rw [e]
  exact powers 2 (by decide) (4/27 : ZMod q)

private theorem bound_C (hq : 5≤q) (c : ZMod q) : (∑ x, C c x) ≤ 3 := by
  have n : (4:ZMod q)≠0 := by simpa using small hq 4 (by decide) (by decide)
  have e (t : ZMod q) : 4*t^3=c ↔ t^3=c/4 := by rw [eq_div_iff n,mul_comm]
  unfold C
  simp_rw [e]
  exact powers 3 (by decide) (c/4)

private theorem banned (L : ZMod q) : (∑ x, ban L x) ≤ 3 := by
  unfold ban
  rw [sum_comm]
  simpa [hits] using powers 3 (by decide) (-1:ZMod q)

private theorem bound_point (hq : 5≤q)
    (miss : ∀ a w : ZMod q, a^3+1≠0 → w≠0 → D (shift L a,w)≠c) (x : ZMod q) :
    3*hits (fun y => D (x,y)) c ≤
      6+2*((hits (shift L) x)^2-4*hits (shift L) x+B L x)+6*ban L x+3*C c x := by
  have n : (3:ZMod q)≠0 := by simpa using small hq 3 (by decide) (by decide)
  have m : hits (fun y => D (x,y)) c ≤ 2 := by
    have eq (y : ZMod q) : D (x,y)=c ↔ y^2=(c-4*x^3)/3 := by
      rw [eq_div_iff n]
      change 4*x^3+3*y^2=c ↔ _
      constructor <;> intro e <;> linear_combination e
    unfold hits
    simp_rw [eq]
    exact powers 2 (by decide) _
  have bn : 0≤ban L x := by unfold ban;exact sum_nonneg fun _ _ => by split_ifs <;> omega
  have cn : 0≤C c x := by unfold C;split <;> omega
  have bn' : 0≤B L x := by unfold B;split <;> omega
  have lo : -3 ≤ (hits (shift L) x)^2-4*hits (shift L) x+B L x := by
    rcases lt_trichotomy (hits (shift L) x) 2 with l|l|l
    · nlinarith only [bn',show hits (shift L) x ≤ 1 by omega]
    · rw [l,B,if_pos (double l)]
      decide
    · nlinarith only [bn',show 3 ≤ hits (shift L) x by omega]
  by_cases empty : hits (shift L) x=0
  · rw [empty]
    omega
  by_cases bad : 0<ban L x
  · omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(univ.filter (fun a => shift L a=x)).card by
    rw [hits_card] at empty; omega)
  have e := (mem_filter.mp ha).2
  have good : a^3+1≠0 := by
    intro z
    have h := single_le_sum (f:=fun t => if shift L t=x then
      (if t^3= -1 then (1:ℤ) else 0) else 0) (fun _ _ => by split_ifs <;> omega) (mem_univ a)
    change _ ≤ ban L x at h
    rw [if_pos e,if_pos (show a^3= -1 by linear_combination z)] at h
    omega
  have small : hits (fun y => D (x,y)) c=C c x := by
    unfold hits
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [D,C]
    · intro b _ nb
      exact if_neg (by rw [←e]; exact miss a b good nb)
  omega

theorem shifted (hq : 173≤q) (L c : ZMod q) (hc : c≠0) :
    ∃ a w : ZMod q, a^3+1≠0 ∧ w≠0 ∧ D (shift L a,w)=c := by
  by_contra! miss
  have h : 5≤q := by omega
  have z := sum_le_sum (s:=univ) (fun x _ => bound_point h miss x)
  have tot : (∑ x, hits (shift L) x)=(q:ℤ) := by rw [hits_total,ZMod.card]
  have m : (∑ x, hits (fun y => D (x,y)) c)=hits D c := by
    unfold hits
    rw [Fintype.sum_prod_type]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,m,tot] at z
  linarith only [z,dense hq c hc,bound_B h L,bound_C h c,banned L,collision h L]

#print axioms shifted
end ThreeCubesResearch.GURec.State.Shift.Orbit
