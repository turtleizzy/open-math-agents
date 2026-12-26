import Dec26FlexOrder
import Dec26GUCovariant

/-! A single congruence on a split cubic for every signed level. -/
namespace ThreeCubesResearch.Flex
open SumOfThreeCubes

def OnSplit (n s : ℤ) (c k w : ℚ) : Prop :=
  4*c^3-splitDiff c k w^2=(s:ℚ)^3*(4*n-s^3)

def Congruent (s : ℤ) (c k w : ℚ) : Prop :=
  ∃ a : ℤ, cubeDiff c k w=(s:ℚ)^2*(2*a-s)

def ViaSplit (n : ℤ) : Prop :=
  ∃ (s : ℤ) (c k w : ℚ),
    s≠0 ∧ regular k w ∧ OnSplit n s c k w ∧ Congruent s c k w

theorem make {n : ℤ} (h : IsSumOfThreeCubes n) : ViaSplit n := by
  obtain ⟨x,y,z,e,hs,hd,hz,ht⟩ := ordered h
  let s := x+y
  let d := x-y
  let u : ℚ := (s:ℚ)*z
  let g : ℚ := (s:ℚ)^2*d
  have ns : (s:ℚ)≠0 := by exact_mod_cast (show s≠0 from hs)
  have nd : (d:ℚ)≠0 := by exact_mod_cast (show d≠0 from sub_ne_zero.mpr hd)
  have ne : 3*u^3+2*g^2≠0 := by
    have eq : 3*u^3+2*g^2=(s:ℚ)^3*testValue x y z := by
      unfold u g s d testValue
      push_cast
      ring
    rw [eq]
    exact mul_ne_zero (pow_ne_zero _ ns) (by exact_mod_cast ht)
  obtain ⟨k,w,hr,eg⟩ := split_exists (h:=u) (g:=g)
    (mul_ne_zero ns (by exact_mod_cast hz)) (mul_ne_zero (pow_ne_zero _ ns) nd) ne
  refine ⟨s,u+gap k w,k,w,hs,hr,?_,x,?_⟩
  · unfold OnSplit
    rw [bridge,add_sub_cancel_right,←eg,e]
    unfold u g d s
    push_cast
    ring
  · rw [←eg]
    unfold g s d
    push_cast
    ring

theorem extract {n s : ℤ} {c k w : ℚ} (hs : s≠0)
    (he : OnSplit n s c k w) (hp : Congruent s c k w) :
    ∃ x y z : ℤ, x+y=s ∧ n=x^3+y^3+z^3 ∧ c=gap k w+(s:ℚ)*z := by
  obtain ⟨x,hx⟩ := hp
  unfold OnSplit at he
  rw [bridge,hx] at he
  have ns : (s:ℚ)≠0 := by exact_mod_cast hs
  have ht : 4*((c-gap k w)/(s:ℚ))^3=((4*(n-x^3-(s-x)^3):ℤ):ℚ) := by
    push_cast
    rw [div_pow,←mul_div_assoc]
    apply (div_eq_iff (pow_ne_zero _ ns)).mpr
    linear_combination he
  obtain ⟨z,hz⟩ := GUCovariant.quarter_cube ht
  rw [hz] at ht
  have hi : 4*z^3=4*(n-x^3-(s-x)^3) := by exact_mod_cast ht
  rw [div_eq_iff ns] at hz
  exact ⟨x,s-x,z,by ring,by omega,by linear_combination hz⟩

theorem via_split_iff (n : ℤ) : IsSumOfThreeCubes n ↔ ViaSplit n := by
  refine ⟨make,?_⟩
  rintro ⟨s,c,k,w,hs,_,he,hp⟩
  obtain ⟨x,y,z,_,e,_⟩ := extract hs he hp
  exact ⟨x,y,z,e⟩

theorem split_criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → ViaSplit n := by
  constructor
  · exact fun h n ha => make ((h n).mpr ha)
  · exact fun h n => ⟨mod_9_of_isSumOfThreeCubes n,
      fun ha => (via_split_iff n).mpr (h n ha)⟩

#print axioms make
#print axioms extract
#print axioms via_split_iff
#print axioms split_criterion

end ThreeCubesResearch.Flex
