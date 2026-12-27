import Dec26MAHallField
import Dec26MAHallLimits
import Mathlib.Algebra.Field.ZMod

/-! Each residue modulo a prime other than seven is a sum of two cubes. -/
namespace ThreeCubesResearch.MAHall
open Finset

variable {p m : ℕ} [Fact p.Prime]

private theorem vanish (hp : p-1=3*m) (hm : 4≤m) {n : ZMod p} (hn : n≠0)
    (bad : ¬ ∃ x y : ZMod p, x^3+y^3=n) :
    (n^m)^3=1 ∧ (n^m)^2+n^m+1=0 ∧
    ∀ x : ZMod p, (x^3+1)^(2*m+1)+n^m*(x^3+1)^(m+1)+(n^m)^2*(x^3+1)^1=0 := by
  have hpow (z : ZMod p) (hz : z≠0) : (z^m)^3=1 := by
    rw [←pow_mul,mul_comm,←hp,ZMod.pow_card_sub_one_eq_one hz]
  have h : n^m≠1 := by
    intro h
    obtain ⟨y,hy⟩ := cube_of_pow hp (by omega) h
    exact bad ⟨0,y,by simpa using hy⟩
  have hu : (n^m)^2+n^m+1=0 := by
    apply (mul_eq_zero.mp (show (n^m-1)*((n^m)^2+n^m+1)=0 by
      linear_combination hpow n hn)).resolve_left (sub_ne_zero.mpr h)
  refine ⟨hpow n hn,hu,?_⟩
  intro x
  by_cases hx : x^3+1=0
  · simp [hx]
  have ne : (x^3+1)^m≠n^m := by
    intro he
    have eq : (n/(x^3+1))^m=1 := by
      rw [div_pow,←he,div_self (pow_ne_zero _ hx)]
    obtain ⟨y,hy⟩ := cube_of_pow hp (by omega) eq
    exact bad ⟨x*y,y,by rw [mul_pow,hy];field_simp⟩
  have hzero : ((x^3+1)^m)^2+n^m*(x^3+1)^m+(n^m)^2=0 := by
    apply (mul_eq_zero.mp (show ((x^3+1)^m-n^m)*
      (((x^3+1)^m)^2+n^m*(x^3+1)^m+(n^m)^2)=0 by
        linear_combination hpow _ hx-hpow n hn)).resolve_left (sub_ne_zero.mpr ne)
  rw [pow_add,mul_comm 2 m,pow_mul,pow_add]
  linear_combination (x^3+1)*hzero

private theorem equations (hp : p-1=3*m) (hm : 4≤m) {w : ZMod p}
    (he : ∀ x : ZMod p, (x^3+1)^(2*m+1)+w*(x^3+1)^(m+1)+w^2*(x^3+1)^1=0)
    (r : ℕ) (hr : r=0 ∨ r=2) :
    binomial_sum p (2*m+1) m r+w*binomial_sum p (m+1) m r+w^2*binomial_sum p 1 m r=0 := by
  let f (x : ZMod p) := x^(3*(if r=0 then 0 else m-r))
  have hz : (∑ x : (ZMod p)ˣ, (((x:ZMod p)^3+1)^(2*m+1)+w*((x:ZMod p)^3+1)^(m+1)+
      w^2*((x:ZMod p)^3+1)^1)*f x)=0 :=
    sum_eq_zero (fun x _ => by rw [he,zero_mul])
  unfold f at hz
  simp only [add_mul,mul_assoc w,mul_assoc (w^2),sum_add_distrib,←mul_sum] at hz
  rw [weighted_sum hp hm le_rfl hr,
    weighted_sum hp hm (by omega : m+1≤2*m+1) hr,
    weighted_sum hp hm (by omega : 1≤2*m+1) hr] at hz
  linear_combination -hz

private theorem choose_two (n : ℕ) :
    2*(((n+1).choose 2:ℕ):ZMod p)=(n+1:ZMod p)*n := by
  have h := Nat.choose_succ_right_eq (n+1) 1
  rw [Nat.choose_one_right,Nat.add_sub_cancel] at h
  rw [mul_comm]
  norm_cast
  exact congrArg (fun i : ℕ => (i:ZMod p)) h

private theorem choose_shift :
    ((2*m+1).choose (m+2):ZMod p)*(m+2) =
    ((2*m+1).choose m:ZMod p)*m := by
  have h := Nat.choose_succ_right_eq (2*m+1) (m+1)
  have he : (2*m+1).choose (m+1)=(2*m+1).choose m := by
    have h := Nat.choose_symm (show m≤2*m+1 by omega)
    rwa [show 2*m+1-m=m+1 by omega] at h
  rw [he,show 2*m+1-(m+1)=m by omega] at h
  norm_cast
  exact congrArg (fun i : ℕ => (i:ZMod p)) h

theorem two_large (hp : p-1=3*m) (hm : 4≤m) (n : ZMod p) :
    ∃ x y : ZMod p, x^3+y^3=n := by
  by_cases hn : n=0
  · exact ⟨0,0,by simp [hn]⟩
  by_contra bad
  obtain ⟨hw,hu,hx⟩ := vanish hp hm hn bad
  let w := n^m
  have e₀ := equations hp hm hx 0 (Or.inl rfl)
  have e₂ := equations hp hm hx 2 (Or.inr rfl)
  simp only [binomial_sum,add_zero,Nat.choose_zero_right,Nat.choose_succ_self_right,
    Nat.choose_eq_zero_of_lt (show 1<m by omega),Nat.choose_eq_zero_of_lt (show 1<2*m by omega),
    Nat.choose_eq_zero_of_lt (show m+1<2*m by omega),Nat.cast_zero,Nat.cast_one,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at e₀
  simp only [binomial_sum,Nat.choose_eq_zero_of_lt (show 1<2 by omega),
    Nat.choose_eq_zero_of_lt (show 1<m+2 by omega),Nat.choose_eq_zero_of_lt (show 1<2*m+2 by omega),
    Nat.choose_eq_zero_of_lt (show m+1<m+2 by omega),Nat.choose_eq_zero_of_lt (show m+1<2*m+2 by omega),
    Nat.choose_eq_zero_of_lt (show 2*m+1<2*m+2 by omega),Nat.cast_zero] at e₂
  have e : (m:ZMod p)*(m+1)*(2*(2*m+1)+m*w)=0 := by
    have he := choose_two (p:=p) (2*m)
    push_cast at he
    unfold w
    linear_combination 2*((m:ZMod p)+2)*e₂-2*m*e₀ + 2*m*hu -
      ((m:ZMod p)+2)*he - ((m:ZMod p)+2)*n^m*choose_two (p:=p) m -
      2*choose_shift (p:=p) (m:=m)
  have hm0 : (m:ZMod p)≠0 :=
    fun h => (not_le.mpr (show m<p by omega))
      (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hm1 : (m:ZMod p)+1≠0 := by
    rw [←Nat.cast_one,←Nat.cast_add]
    exact fun h => (not_le.mpr (show m+1<p by omega))
      (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have ew := (mul_eq_zero.mp e).resolve_left (mul_ne_zero hm0 hm1)
  have em : 3*(m:ZMod p)+1=0 := by
    have eh : 3*m+1=p := by omega
    simpa using (show ((3*m+1:ℕ):ZMod p)=0 by rw [eh,ZMod.natCast_self])
  have heq : n^m=2 := by
    change w=2
    apply mul_left_cancel₀ hm0
    linear_combination ew-2*em
  rw [heq] at hw
  have h7 : ((7:ℕ):ZMod p)=0 := by push_cast; linear_combination hw
  exact (not_le.mpr (show 7<p by omega))
    (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h7))

private theorem two_three : ∀ n : ZMod 3, ∃ x y : ZMod 3, x^3+y^3=n := by decide +kernel

theorem two_cubes (hp : p≠7) (n : ZMod p) : ∃ x y : ZMod p, x^3+y^3=n := by
  have h : p.Prime := Fact.out
  by_cases h3 : p=3
  · subst p
    exact two_three n
  have hp2 := h.two_le
  have hmod : p%3≠0 := by
    intro hd
    exact h3 ((h.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hd)).resolve_left (by decide)).symm
  by_cases h1 : p%3=1
  · have ne4 : p≠4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ h)
    have ne10 : p≠10 := fun e => (by decide : ¬Nat.Prime 10) (e ▸ h)
    exact two_large (m:=p/3) (by omega) (by omega) n
  by_cases hn : n=0
  · exact ⟨0,0,by simp [hn]⟩
  refine ⟨n^((2*p-1)/3),0,?_⟩
  rw [←pow_mul,show (2*p-1)/3*3=(p-1)*2+1 by omega,pow_add,pow_mul,
    ZMod.pow_card_sub_one_eq_one hn]
  simp

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

set_option maxRecDepth 4000 in
theorem seven_row :
    (den (1:ZMod 7)≠0) ∧
    (1+6*P (1:ZMod 7) 3=6) ∧ (1-6*P (1:ZMod 7) 3=3) ∧ (-6*Q (1:ZMod 7) 3=3) ∧
    (6^3+3^3+3^3=(4:ZMod 7)) := by decide +kernel

#print axioms two_cubes
#print axioms seven_row
end ThreeCubesResearch.MAHall
