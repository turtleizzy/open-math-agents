import Mathlib.Tactic.Choose
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Elementary lifting over a commutative ring with a nilpotent element. -/
namespace ThreeCubesResearch.BinaryFamily.Lift

variable {R : Type*} [CommRing R] {n u v : R} {f g : R → R}

/-- In every quotient the value depends only on the product with n. -/
def Stable (n : R) (f : R → R) : Prop :=
  ∀ (I : Ideal R) (x y : R), Ideal.Quotient.mk I (n*x)=Ideal.Quotient.mk I (n*y) →
    Ideal.Quotient.mk I (f x)=Ideal.Quotient.mk I (f y)

theorem Stable.pow (n : R) (i : ℕ) : Stable n (fun x => n*x^i) := by
  intro I x y h
  simp only [map_mul,map_pow] at h ⊢
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_succ,← mul_assoc,ih]
    linear_combination (Ideal.Quotient.mk I y)^i*h

theorem Stable.solve (hf : Stable n f) (hg : Stable n g) (hu : ∀ x, IsUnit (g x)) :
    ∃ k : R → R, Stable n k ∧ ∀ x, g x*k x=f x := by
  choose k hk using fun x => (hu x).dvd (a:=f x)
  refine ⟨k,?_, fun x => (hk x).symm⟩
  intro I x y h
  have q := hf I x y h
  rw [hk x,hk y,map_mul,map_mul,hg I x y h] at q
  exact ((hu y).map (Ideal.Quotient.mk I)).mul_right_inj.mp q

theorem Stable.fixed (hf : Stable n f) (hn : IsNilpotent n) : ∃ x, f x=x := by
  have approx (i : ℕ) : ∃ x, n^i ∣ f x-x := by
    induction i with
    | zero => exact ⟨0,by simp⟩
    | succ i ih =>
      obtain ⟨x,hx⟩ := ih
      refine ⟨f x, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
      apply hf
      rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,←mul_sub,pow_succ']
      exact mul_dvd_mul_left n hx
  obtain ⟨i,hi⟩ := hn
  obtain ⟨x,hx⟩ := approx i
  rw [hi, zero_dvd_iff,sub_eq_zero] at hx
  exact ⟨x,hx⟩

abbrev reduce (n : R) := Ideal.Quotient.mk (Ideal.span ({n} : Set R))

@[simp] theorem reduce_self (n : R) : reduce n n=0 := by
  rw [reduce,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

theorem nil_of_eq (hn : IsNilpotent n) (h : reduce n v=reduce n u) :
    IsNilpotent (v-u) := by
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,by rw [hc,mul_pow,hi,zero_mul]⟩

theorem unit_of_eq (hn : IsNilpotent n) (h : reduce n v=reduce n u)
    (hu : IsUnit u) : IsUnit v := by
  simpa using (nil_of_eq hn h).isUnit_add_right_of_commute hu (Commute.all _ _)

theorem lift_square (hn : IsNilpotent n) (h2 : IsUnit (2:R))
    (h : reduce n v=reduce n (u^2)) (hu : IsUnit u) : IsSquare v := by
  let d := v-u^2
  have hd : IsNilpotent d := nil_of_eq hn h
  have h1 : Stable d (fun x => 1-d*x^2) := by
    intro I x y he
    rw [map_sub,map_sub,Stable.pow d 2 I x y he]
  have h0 : Stable d (fun _ => 2*u) := fun _ _ _ _ => rfl
  obtain ⟨k,hk,hk'⟩ := h1.solve h0 (fun _ => h2.mul hu)
  obtain ⟨x,hx⟩ := hk.fixed hd
  have he := hk' x
  rw [hx] at he
  refine ⟨u+d*x,?_⟩
  change 2*u*x=1-d*x^2 at he
  unfold d at *
  linear_combination -(v-u^2)*he


theorem Stable.linear (n a b c : R) :
    Stable n (fun x => a+n*x^2*b+n*x^3*c) := by
  intro I x y h
  rw [map_add,map_add,map_add,map_add,map_mul _ (n*x^3),map_mul _ (n*y^3),
    map_mul _ (n*x^2),map_mul _ (n*y^2),Stable.pow n 2 I x y h,Stable.pow n 3 I x y h]

theorem Stable.lift (n a b c : R) (hn : IsNilpotent n) (ha : IsUnit a) (x : R) :
    IsUnit (a+n*x^2*b+n*x^3*c) := by
  apply unit_of_eq hn _ ha
  simp

#print axioms Stable.fixed
#print axioms lift_square

end ThreeCubesResearch.BinaryFamily.Lift
