import Dec27GEOrbitMoment

/-! Bound the self-collisions of x ↦ L+x−x³ by a parametrized conic. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit
open Finset

variable {q : ℕ} [Fact q.Prime]

def shift (L a : ZMod q) := L+a-a^3

private def parameter : Option (ZMod q) → ZMod q × ZMod q
  | none => (1,-1)
  | some s =>
      let t := -(2+s)/(1+s+s^2)
      (1+t,s*t)

private theorem line (hq : 5≤q) (a b : ZMod q) (h : a^2+a*b+b^2=1) :
    ∃ z, parameter z=(a,b) := by
  by_cases ha : a=1
  · subst a
    have e : b*(b+1)=0 := by linear_combination h
    rcases mul_eq_zero.mp e with e|e
    · subst b
      exact ⟨some (-2),by simp [parameter]⟩
    exact ⟨none,by rw [show b= -1 by linear_combination e];rfl⟩
  let s := b/(a-1)
  have t : s*(a-1)=b := div_mul_cancel₀ _ (sub_ne_zero.mpr ha)
  have m : (a-1)*(1+s+s^2)= -(2+s) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
    linear_combination h+(a+s*(a-1)+b)*t
  have v : 1+s+s^2≠0 := by
    intro l
    rw [l,mul_zero] at m
    have e : s= -2 := by linear_combination m
    rw [e] at l
    have n3 : (3:ZMod q)≠0 := by simpa using small hq 3 (by decide) (by decide)
    exact n3 (by linear_combination l)
  have u : -(2+s)/(1+s+s^2)=a-1 := (eq_div_iff v).mpr m |>.symm
  exact ⟨some s,by simp only [parameter,u,t,show 1+(a-1)=a by ring]⟩

theorem collision (hq : 5≤q) (L : ZMod q) :
    (∑ x, (hits (shift L) x)^2) ≤ 2*(q:ℤ)+1 := by
  let S := univ.filter (fun z : ZMod q × ZMod q => z.1^2+z.1*z.2+z.2^2=1)
  have m : S ⊆ univ.image parameter := by
    rintro ⟨a,b⟩ h
    obtain ⟨z,e⟩ := line hq a b (mem_filter.mp h).2
    exact mem_image.mpr ⟨z,mem_univ _,e⟩
  have k : S.card≤q+1 :=
    (card_le_card m).trans (card_image_le.trans (by simp [ZMod.card]))
  rw [hits_moment]
  calc
    _ ≤ ∑ a : ZMod q, ∑ b : ZMod q,
        ((if b=a then (1:ℤ) else 0)+(if a^2+a*b+b^2=1 then 1 else 0)) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      by_cases eq : shift L b=shift L a
      · have e : (a-b)*(a^2+a*b+b^2-1)=0 := by unfold shift at eq;linear_combination eq
        rcases mul_eq_zero.mp e with l|l
        · rw [sub_eq_zero.mp l,if_pos (show b=b from rfl)]
          split_ifs <;> omega
        rw [if_pos (sub_eq_zero.mp l)]
        split_ifs <;> omega
      split_ifs <;> omega
    _ = (q:ℤ)+S.card := by
      simp only [sum_add_distrib]
      have t : (∑ a : ZMod q, ∑ b : ZMod q,
          if a^2+a*b+b^2=1 then (1:ℤ) else 0)=S.card := by
        rw [←Fintype.sum_prod_type' (fun a b : ZMod q =>
          if a^2+a*b+b^2=1 then (1:ℤ) else 0)]
        simp [S]
      rw [t]
      simp [ZMod.card]
    _ ≤ _ := by omega

#print axioms collision
end ThreeCubesResearch.GURec.State.Shift.Orbit
