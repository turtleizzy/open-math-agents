import Dec30QCLineShift
import Dec26MAHallField

/-! The split-prime input with two prescribed cubic classes. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {p m : ℕ} [Fact p.Prime]

theorem unity (hp : 43≤p) (h : p-1=3*m) :
    ∃ w : ZMod p, w^2+w+1=0 ∧ w ≠ w^2 := by
  have hn : ¬∀ z : (ZMod p)ˣ, z^m=1 := by
    rw [FiniteField.forall_pow_eq_one_iff,ZMod.card,h]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  obtain ⟨u,hu⟩ := not_forall.mp hn
  let w := (u:ZMod p)^m
  have hu₁ : w≠1 := fun h => hu (Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h))
  have hu₀ : w≠0 := pow_ne_zero _ (Units.ne_zero _)
  have h₃ : w^3=1 := by
    unfold w
    rw [←pow_mul,mul_comm m,←h,ZMod.pow_card_sub_one_eq_one (Units.ne_zero _)]
  refine ⟨w,mul_left_cancel₀ (sub_ne_zero.mpr hu₁) ?_,?_⟩
  · linear_combination h₃
  · intro e
    apply hu₁
    apply mul_left_cancel₀ hu₀
    linear_combination -e

theorem separated (hp : 43≤p) (h : p-1=3*m) {a b : ZMod p} (ha : a≠0) (hb : b≠0) :
    ∃ x t d : ZMod p, x+1≠0 ∧ x^2+x+1≠0 ∧ t≠0 ∧ d≠0 ∧ x=a*t^3 ∧ x+1=b*d^3 := by
  have pow {w : ZMod p} (hw : w≠0) : (w^m)^3=1 := by
    rw [←pow_mul,mul_comm m,←h,ZMod.pow_card_sub_one_eq_one hw]
  obtain ⟨x,hx,hx₁,hx₂,he,hf⟩ := shift hp h (pow ha) (pow hb)
  have lift {y w : ZMod p} (hy : y≠0) (hw : w≠0) (he : y^m=w^m) :
      ∃ t : ZMod p, t≠0 ∧ y=w*t^3 := by
    obtain ⟨t,ht⟩ := MAHall.cube_of_pow h (by omega)
      (show (y/w)^m=1 by rw [div_pow,he,div_self (pow_ne_zero _ hw)])
    refine ⟨t,fun e => div_ne_zero hy hw (by rw [←ht,e]; simp),?_⟩
    rw [ht,mul_div_cancel₀ _ hw]
  obtain ⟨t,ht,et⟩ := lift hx ha he
  obtain ⟨d,hd,ed⟩ := lift hx₁ hb hf
  exact ⟨x,t,d,hx₁,hx₂,ht,hd,et,ed⟩

#print axioms unity
#print axioms separated

end Line

end ThreeCubesResearch.QC
