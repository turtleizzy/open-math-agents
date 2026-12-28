import Mathlib

/-! An elementary second moment for a quadratic-cubic equation over a prime
field. All counts are embedded in the integers before subtraction. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit
open Finset Polynomial

section Count

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

def hits (f : A → B) (b : B) : ℤ := ∑ a, if f a=b then (1:ℤ) else 0

omit [Fintype B] in
theorem hits_card (f : A → B) (b : B) :
    hits f b=((univ.filter (fun a => f a=b)).card:ℤ) := by
  simp [hits]

theorem hits_sum (f : A → B) (g : B → ℤ) :
    ∑ b, hits f b*g b=∑ a, g (f a) := by
  unfold hits
  simp only [sum_mul]
  rw [sum_comm]
  simp

theorem hits_total (f : A → B) : ∑ b, hits f b=Fintype.card A := by
  simpa using hits_sum f (fun _ => 1)

theorem hits_moment (f : A → B) :
    ∑ b, (hits f b)^2=∑ a, ∑ t, if f t=f a then (1:ℤ) else 0 := by
  simpa only [sq,hits] using hits_sum f (hits f)

end Count

variable {q : ℕ} [Fact q.Prime]

theorem hits_bound {f : ZMod q → ZMod q} {a : ZMod q}
    {P : (ZMod q)[X]} (pp : P≠0) (h : ∀ t, f t=a → eval t P=0) :
    hits f a ≤ P.natDegree := by
  rw [hits_card,Int.ofNat_le]
  apply card_le_degree_of_subset_roots
  intro t ht
  exact (mem_roots pp).mpr (h _ (mem_filter.mp (Finset.mem_val.mp ht)).2)

theorem powers (k : ℕ) (hk : 0<k) (a : ZMod q) :
    hits (fun t => t^k) a ≤ k := by
  have b := hits_bound (f:=fun t => t^k) (a:=a) (X_pow_sub_C_ne_zero hk a)
    (by intro t h; simp [h])
  simpa using b

theorem small (hq : 5≤q) (a : ℕ) (ha : 0<a) (lt : a<5) : (a:ZMod q)≠0 :=
    fun e => Nat.not_dvd_of_pos_of_lt ha (lt.trans_le hq) ((ZMod.natCast_eq_zero_iff a q).mp e)

def D (z : ZMod q × ZMod q) : ZMod q := 4*z.1^3+3*z.2^2

private theorem product_count (a : ZMod q) :
    (∑ z : ZMod q × ZMod q, if z.1*z.2=a then (1:ℤ) else 0)=
      (q:ℤ)-1+(q:ℤ)*(if a=0 then 1 else 0) := by
  rw [Fintype.sum_prod_type]
  have e (x : ZMod q) : (∑ y, if x*y=a then (1:ℤ) else 0)=
      1+(if x=0 then (q:ℤ)*(if a=0 then 1 else 0)-1 else 0) := by
    by_cases hx : x=0
    · subst x
      by_cases ha : a=0 <;> simp [ha,eq_comm,ZMod.card]
    · have l (y : ZMod q) : x*y=a ↔ y=a/x := by rw [eq_div_iff hx,mul_comm x]
      simp_rw [l]
      simp [hx]
  simp_rw [e]
  simp [sum_add_distrib,ZMod.card]
  ring

private theorem pair_count (hq : 5≤q) (x t : ZMod q) :
    (∑ y : ZMod q, ∑ z : ZMod q, if D (t,z)=D (x,y) then (1:ℤ) else 0)=
      (q:ℤ)-1+(q:ℤ)*(if t^3=x^3 then 1 else 0) := by
  have h2 : (2:ZMod q)≠0 := by simpa using small hq 2 (by decide) (by decide)
  have h3 : (3:ZMod q)≠0 := by simpa using small hq 3 (by decide) (by decide)
  have h4 : (4:ZMod q)≠0 := by simpa using small hq 4 (by decide) (by decide)
  let a := 4*(t^3-x^3)/3
  let e : (ZMod q × ZMod q) ≃ (ZMod q × ZMod q) :=
    ⟨fun v => (v.1-v.2,v.1+v.2),fun w => ((w.2+w.1)/2,(w.2-w.1)/2),
      by intro v;ext <;> dsimp <;> field_simp <;> ring,
      by intro w;ext <;> dsimp <;> field_simp <;> ring⟩
  have hc := product_count a
  rw [←e.sum_comp (fun z => if z.1*z.2=a then (1:ℤ) else 0),Fintype.sum_prod_type] at hc
  have iff (y z : ZMod q) : D (t,z)=D (x,y) ↔
      (e (y,z)).1 * (e (y,z)).2=a := by
    change 4*t^3+3*z^2=4*x^3+3*y^2 ↔ (y-z)*(y+z)=4*(t^3-x^3)/3
    rw [eq_div_iff h3]
    constructor <;> intro h <;> linear_combination -h
  simp_rw [iff]
  rw [hc]
  simp [a,div_eq_zero_iff,h3,h4,sub_eq_zero]

theorem variance (hq : 5≤q) :
    (∑ c : ZMod q, (hits D c-(q:ℤ))^2) ≤ 2*(q:ℤ)^2 := by
  have a : (∑ c : ZMod q, hits D c)=(q:ℤ)^2 := by
    simp [hits_total,Fintype.card_prod,ZMod.card,sq]
  have b : (∑ c : ZMod q, (hits D c)^2) ≤ (q:ℤ)^2*((q:ℤ)+2) := by
    rw [hits_moment]
    simp only [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : ZMod q, ((q:ℤ)*((q:ℤ)-1)+(q:ℤ)*3) := by
        refine sum_le_sum fun x _ => ?_
        rw [sum_comm]
        simp_rw [pair_count hq x]
        rw [sum_add_distrib,←mul_sum]
        have m := powers 3 (by decide) (x^3)
        simpa [hits,ZMod.card,mul_sub] using add_le_add_right
          (mul_le_mul_of_nonneg_left m (Int.natCast_nonneg q)) ((q:ℤ)*((q:ℤ)-1))
      _ = _ := by simp [ZMod.card];ring
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,a,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  linarith only [b]

#print axioms variance
end ThreeCubesResearch.GURec.State.Shift.Orbit
