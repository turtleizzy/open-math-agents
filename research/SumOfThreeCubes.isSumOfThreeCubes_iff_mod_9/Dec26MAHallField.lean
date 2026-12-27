import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Coefficient extraction on finite fields for the two-cube local input. -/
namespace ThreeCubesResearch.MAHall
open Finset

variable {p m : ℕ} [Fact p.Prime]

theorem cube_of_pow (hp : p-1=3*m) (hm : 0<m)
    {x : ZMod p} (hx : x^m=1) : ∃ y : ZMod p, y^3=x := by
  have nx : x≠0 := by
    intro h
    rw [h,zero_pow hm.ne'] at hx
    exact zero_ne_one hx
  let u := Units.mk0 x nx
  have hu : u^m=1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hx
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=(ZMod p)ˣ)
  obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff u g).mp (hg u)
  have hgi : g^(i*m)=1 := by rw [pow_mul,hi,hu]
  have hall : ∀ v : (ZMod p)ˣ, v^(i*m)=1 := by
    intro v
    obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff v g).mp (hg v)
    rw [←hj,←pow_mul,mul_comm j,pow_mul,hgi,one_pow]
  have hd := (FiniteField.forall_pow_eq_one_iff (ZMod p) (i*m)).mp hall
  rw [ZMod.card,hp,mul_comm 3,mul_comm i] at hd
  obtain ⟨j,hj⟩ := (Nat.mul_dvd_mul_iff_left hm).mp hd
  refine ⟨↑(g^j),?_⟩
  rw [←Units.val_pow_eq_pow_val,←pow_mul,mul_comm j,←hj,hi]
  rfl

private theorem filter_index {i r : ℕ} (hm : 4≤m) (hi : i≤2*m+1)
    (hr : r=0 ∨ r=2) :
    m∣i+(if r=0 then 0 else m-r) ↔ i=r ∨ i=m+r ∨ i=2*m+r := by
  constructor
  · rintro ⟨j,hj⟩
    have h : m*j<m*3 := by rcases hr with rfl|rfl <;> simp at hj <;> omega
    have hj' := Nat.lt_of_mul_lt_mul_left h
    interval_cases j <;> rcases hr with rfl|rfl <;> simp at hj <;> omega
  · rcases hr with rfl|rfl <;> simp only [if_true,OfNat.ofNat_ne_zero,if_false]
    · rintro (rfl|rfl|rfl) <;> simp
    · rintro (rfl|rfl|rfl)
      · exact ⟨1,by omega⟩
      · exact ⟨2,by omega⟩
      · exact ⟨3,by omega⟩

private theorem sum_choose (n k : ℕ) :
    (∑ i ∈ range (n+1), if i=k then (n.choose i : ZMod p) else 0) = n.choose k := by
  rw [sum_ite_eq']
  split
  · rfl
  · next h =>
    rw [Nat.choose_eq_zero_of_lt (show n<k by simp at h;omega), Nat.cast_zero]

def binomial_sum (p n m r : ℕ) : ZMod p :=
  (n.choose r : ZMod p)+n.choose (m+r)+n.choose (2*m+r)

theorem weighted_sum (hp : p-1=3*m) (hm : 4≤m) {n r : ℕ}
    (hn : n≤2*m+1) (hr : r=0 ∨ r=2) :
    (∑ x : (ZMod p)ˣ, ((x:ZMod p)^3+1)^n*(x:ZMod p)^(3*(if r=0 then 0 else m-r))) =
      -binomial_sum p n m r := by
  let d := if r=0 then 0 else m-r
  simp_rw [add_pow,one_pow,mul_one,sum_mul]
  rw [sum_comm]
  unfold binomial_sum
  rw [←sum_choose n r,←sum_choose n (m+r),←sum_choose n (2*m+r),
    ←sum_add_distrib,←sum_add_distrib,←sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have hle : i≤2*m+1 := Nat.le_trans (by simpa using hi : i≤n) hn
  have h :
      (∑ x : (ZMod p)ˣ, ((x:ZMod p)^3)^i*n.choose i*(x:ZMod p)^(3*d)) =
        (n.choose i:ZMod p) * ∑ x : (ZMod p)ˣ, (x:ZMod p)^(3*(i+d)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_add,pow_add,pow_mul]
    ring
  rw [h,FiniteField.sum_pow_units,ZMod.card,hp]
  simp only [Nat.mul_dvd_mul_iff_left (by decide : 0<3),d,filter_index hm hle hr]
  split_ifs <;> first | omega | ring

#print axioms cube_of_pow
#print axioms weighted_sum
end ThreeCubesResearch.MAHall
