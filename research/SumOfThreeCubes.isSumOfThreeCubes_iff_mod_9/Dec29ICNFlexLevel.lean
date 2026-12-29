import Dec29ICNFlexTwo

/-! The same cyclic mark must pass both local tests. -/
namespace ThreeCubesResearch.ICN.Section.Flex

theorem cube_two (x : ℤ) : 2∣x^3-x := by
  have h : ∀ t : ZMod 2, t^3-t=0 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  exact h _

theorem third (x : ℤ) : 3∣x ↔ (3:ZMod 9)*x=0 := by
  rw [←Int.cast_ofNat (R:=ZMod 9) (n:=3),←Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

theorem same (x y z : ℤ) (a : 3∣sum x y z) (b : ¬9∣sum x y z) :
    ¬3∣y ∧ ¬3∣x+y ∧ ¬3∣z+y ∧ 3∣x-z := by
  have h : ∀ u v w : ZMod 9, 3*(u^3+v^3+w^3)=0 → u^3+v^3+w^3≠0 →
      3*v≠0 ∧ 3*(u+v)≠0 ∧ 3*(w+v)≠0 ∧ 3*(u-w)=0 := by decide +kernel
  rw [third] at a
  have e : ((sum x y z):ZMod 9) ≠ 0 := fun q=>b ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp q)
  simp only [third]
  unfold sum at e a
  push_cast at a e ⊢
  exact h _ _ _ a e

def Local (n x y z : ℤ) := (3∣n → ¬9∣n → 9∣x-z) ∧ (AtTwo n → 2∣y)

theorem Both.local {n x y z : ℤ} (h : Both w n x y z) (e : sum x y z=n) : Local n x y z := by
  subst n
  constructor
  · intro a b
    obtain ⟨i,j,k,l⟩ := same x y z a b
    exact h.nine a b i j k l
  intro d
  apply h.even d
  have i : 2∣sum x y z := by
    obtain ⟨s,m,_,q|q⟩ := d
    · exact ⟨s^3*m,by rw [q];ring⟩
    exact ⟨2*s^3*m,by rw [q];ring⟩
  unfold sum at i
  have := cube_two x
  have := cube_two y
  have := cube_two z
  omega

theorem local_marks {a b c : ℤ} (h : Hit a b c) :
    Local (sum a b c) a b c ∨ Local (sum a b c) b c a ∨ Local (sum a b c) c a b := by
  rcases marks primitive_w h with i|i|i
  · exact .inl (i.local rfl)
  · exact .inr (.inl (i.local (by unfold sum;ring)))
  · exact .inr (.inr (i.local (by unfold sum;ring)))

theorem missed57 : sum 1 4 (-2) = 57 ∧ ¬Hit 1 4 (-2) := by
  refine ⟨by decide,fun h=>?_⟩
  have d := local_marks h
  simp only [Local, sum] at d
  norm_num at d

theorem missed60 : sum (-4) (-1) 5 = 60 ∧ ¬Hit (-4) (-1) 5 := by
  refine ⟨by decide,fun h=>?_⟩
  have d := local_marks h
  have e : sum (-4) (-1) 5 = 60 := by decide
  have v : AtTwo 60 := atTwo_of_small (by decide) (by decide)
  rw [e] at d
  simp only [Local] at d
  norm_num [v] at d

#print axioms same
#print axioms local_marks
#print axioms missed57
#print axioms missed60
end ThreeCubesResearch.ICN.Section.Flex
