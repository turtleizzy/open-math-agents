import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Midpoint rigidity in the signed class 3 modulo 9. -/
namespace ThreeCubesResearch.Dec27GE.Midpoint

def L (a b c r s t : ℤ) :=
  (1+3*a)^2*r+(1+3*b)^2*s+(1+3*c)^2*t
def Q (a b c r s t : ℤ) :=
  (1+3*a)*r^2+(1+3*b)*s^2+(1+3*c)*t^2
def R (r s t : ℤ) := r^3+s^3+t^3
def F (a b c : ℤ) := (1+3*a)^3+(1+3*b)^3+(1+3*c)^3

theorem residue (a b c r s t d : ℤ) (h : L a b c r s t+3*d*R r s t=0) :
    (3∣r ∧ 3∣s ∧ 3∣t) ∨ 9∣3*Q a b c r s t+3 ∨ 9∣Q a b c r s t+3 := by
  have h3 : (3:ℤ)∣R r s t := by
    have e := congrArg (fun x : ℤ => (x:ZMod 3)) h
    unfold L R at e
    push_cast at e
    have z : (3:ZMod 3)=0 := by decide
    simp [z] at e
    have chk : ∀ x : ZMod 3, x^3=x := by decide
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    unfold R
    push_cast
    simpa only [chk] using e
  have h9 : (9:ℤ)∣L a b c r s t := by
    obtain ⟨w,hw⟩ := h3
    refine ⟨-d*w,?_⟩
    linear_combination h - 3*d*hw
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr h9
  unfold L at he
  push_cast at he
  let u (a r : ZMod 9) := (1+3*a)^2*r
  have step : ∀ a r : ZMod 9,
      3*u a r=3*r ∧ u a r^2=(1+3*a)*r^2 := by decide
  have test : ∀ x y : ZMod 9,
      let z := -(x+y)
      let q := x^2+y^2+z^2
      (3*x=0 ∧ 3*y=0 ∧ 3*z=0) ∨ 3*q+3=0 ∨ q+3=0 := by decide
  have e : -(u a r+u b s)=u c t := (neg_eq_of_add_eq_zero_right he)
  have ht := test (u a r) (u b s)
  dsimp only at ht
  simp only [e, (step _ _).1, (step _ _).2] at ht
  have div : ∀ x : ℤ, (3:ZMod 9)*x=0 → 3∣x := by
    intro x hx
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*x) 9).mp (by push_cast; exact hx)
    omega
  rcases ht with ⟨hr,hs,ht⟩|h|h
  · exact Or.inl ⟨div _ hr,div _ hs,div _ ht⟩
  · right; left
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by unfold Q; push_cast; exact h)
  · right; right
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by unfold Q; push_cast; exact h)

theorem leading (a b c r s t d : ℤ) (h : L a b c r s t+3*d*R r s t=0)
    (nz : ¬(r=0 ∧ s=0 ∧ t=0)) :
    ∃ (j : ℕ) (e : ℤ), -Q a b c r s t=3^j*(1+3*e) := by
  induction w : r.natAbs+s.natAbs+t.natAbs using Nat.strong_induction_on
      generalizing r s t d with
  | h N ih =>
    rcases residue a b c r s t d h with ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩|⟨e,he⟩|⟨e,he⟩
    · subst r s t
      have nz' : ¬(x=0 ∧ y=0 ∧ z=0) := by omega
      have small : x.natAbs+y.natAbs+z.natAbs<N := by omega
      have h' : L a b c x y z+3*(9*d)*R x y z=0 := by
        unfold L R at h ⊢
        apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
        linear_combination h
      obtain ⟨j,e,hj⟩ := ih _ small x y z (9*d) h' nz' rfl
      refine ⟨j+2,e,?_⟩
      rw [pow_add]
      unfold Q at hj ⊢
      linear_combination 9*hj
    · exact ⟨0,-e,by simp only [pow_zero,one_mul]; omega⟩
    · exact ⟨1,-e,by simp only [pow_one]; omega⟩

theorem rigid (a b c r s t : ℤ) (h : L a b c r s t+3*R r s t=0)
    (e : Q a b c r s t=0) : r=0 ∧ s=0 ∧ t=0 := by
  by_contra nz
  obtain ⟨j,e',hj⟩ := leading a b c r s t 1 (by simpa using h) nz
  rw [e,neg_zero] at hj
  exact (mul_ne_zero (pow_ne_zero j (by decide : (3:ℤ)≠0)) (by omega)) hj.symm

theorem midpoint (a b c r s t n : ℤ)
    (hp : F (a+r) (b+s) (c+t)=n) (hm : F (a-r) (b-s) (c-t)=n)
    (nz : ¬(r=0 ∧ s=0 ∧ t=0)) :
    ∃ (j : ℕ) (e : ℤ), F a b c-n=3^(j+3)*(1+3*e) := by
  have h : L a b c r s t+3*1*R r s t=0 := by
    unfold L R
    unfold F at hp hm
    apply mul_left_cancel₀ (show (18:ℤ) ≠ 0 by decide)
    linear_combination hp-hm
  obtain ⟨j,e,hj⟩ := leading a b c r s t 1 h nz
  refine ⟨j,e,?_⟩
  rw [pow_add, mul_right_comm (3^j), ←hj]
  unfold Q
  unfold F at hp hm ⊢
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination hp+hm

theorem no_progression (a b c r s t n : ℤ)
    (hp : F (a+r) (b+s) (c+t)=n) (hm : F (a-r) (b-s) (c-t)=n)
    (hc : F a b c=n) : r=0 ∧ s=0 ∧ t=0 := by
  by_contra nz
  obtain ⟨j,e,hj⟩ := midpoint a b c r s t n hp hm nz
  rw [hc,sub_self] at hj
  exact (mul_ne_zero (pow_ne_zero (j+3) (by decide : (3:ℤ)≠0)) (by omega)) hj.symm

end ThreeCubesResearch.Dec27GE.Midpoint

#print axioms ThreeCubesResearch.Dec27GE.Midpoint.leading
#print axioms ThreeCubesResearch.Dec27GE.Midpoint.rigid
#print axioms ThreeCubesResearch.Dec27GE.Midpoint.midpoint
#print axioms ThreeCubesResearch.Dec27GE.Midpoint.no_progression
