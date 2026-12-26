import Dec26FlexSplit

/-! Choice of ordering for the nonsingular transfer. -/
namespace ThreeCubesResearch.Flex
open SumOfThreeCubes

def testValue (x y z : ℤ) := 3*z^3+2*(x+y)*(x-y)^2

def Ordered (n : ℤ) : Prop :=
  ∃ x y z : ℤ, n=x^3+y^3+z^3 ∧ x+y≠0 ∧ x≠y ∧ z≠0 ∧ testValue x y z≠0

theorem two_tests {x y z : ℤ} (hx : x≠0) (hne : x≠z)
    (hz : testValue x y z=0) : testValue y z x≠0 := by
  intro he
  have h : (x-z)*((x+2*y+z)^2+x^2+z^2)=0 := by
    unfold testValue at hz he
    linear_combination 2*he-2*hz
  exact (mul_ne_zero (sub_ne_zero.mpr hne) (show 0<(x+2*y+z)^2+x^2+z^2 by
    have := sq_pos_of_ne_zero hx
    positivity).ne') h

theorem repeated (x y : ℤ) (hx : x≠0) : testValue x y x≠0 := by
  intro he
  unfold testValue at he
  have hx2 : Even (3*x^3) := ⟨-(x+y)*(x-y)^2,by linear_combination he⟩
  have ev : Even x := (Int.even_pow.mp
    ((Int.even_mul.mp hx2).resolve_left (by decide))).1
  obtain ⟨u,rfl⟩ := ev
  have hv : Even ((u+u+y)*(u+u-y)^2) := by
    refine ⟨-6*u^3,?_⟩
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    linear_combination he
  have ey : Even y := by
    rw [Int.even_mul,Int.even_pow] at hv
    simp only [Int.even_iff] at hv ⊢
    omega
  obtain ⟨v,rfl⟩ := ey
  apply repeated u v (by omega)
  unfold testValue
  apply mul_left_cancel₀ (by decide : (8:ℤ)≠0)
  linear_combination he
termination_by x.natAbs
decreasing_by omega

theorem order_cube (a : ℤ) : Ordered (a^3) := by
  by_cases e : a=1 ∨ a= -1
  · rcases e with rfl|rfl
    · exact ⟨1,2,-2,by decide,by decide,by decide,by decide,by unfold testValue;norm_num⟩
    · exact ⟨-1,-2,2,by decide,by decide,by decide,by decide,by unfold testValue;norm_num⟩
  refine ⟨a,1,-1,by ring,by omega,by omega,by decide,?_⟩
  unfold testValue
  intro h
  have eq : 2*((a+1)*(a-1)^2)=3 := by linear_combination h
  omega

variable {n x y z : ℤ}

private theorem nz_pair (hn : ¬∃ u : ℤ, u^3=n)
    (e : n=x^3+y^3+z^3) : x+y≠0 := by
  intro he
  apply hn
  exact ⟨z,by linear_combination -e-(x^2-x*y+y^2)*he⟩

private theorem twice (hn : ¬∃ u : ℤ, u^3=n) (e : n=x^3+y^3+x^3) : Ordered n := by
  have hx : x≠0 := fun h => hn ⟨y,by rw [e,h]; ring⟩
  by_cases he : x=y
  · subst y
    have h : n=(4*x)^3+(-5*x)^3+(4*x)^3 := by linear_combination e
    exact ⟨_,_,_,h,nz_pair hn h,by omega,by omega,repeated _ _ (by omega)⟩
  exact ⟨_,_,_,e,nz_pair hn e,he,hx,repeated _ _ hx⟩

private theorem choose_two (hn : ¬∃ u : ℤ, u^3=n)
    (e : n=x^3+y^3+z^3) (hx : x≠0) (hz : z≠0) : Ordered n := by
  by_cases hxy : x=y
  · subst y
    exact twice (x:=x) (y:=z) hn (by linear_combination e)
  by_cases hyz : y=z
  · subst y
    exact twice (x:=z) (y:=x) hn (by linear_combination e)
  by_cases hxz : x=z
  · subst z
    exact twice hn e
  by_cases he : testValue x y z=0
  · have f : n=y^3+z^3+x^3 := by linear_combination e
    exact ⟨_,_,_,f,nz_pair hn f,hyz,hx,two_tests hx hxz he⟩
  exact ⟨_,_,_,e,nz_pair hn e,hxy,hz,he⟩

theorem ordered (h : IsSumOfThreeCubes n) : Ordered n := by
  by_cases hc : ∃ u : ℤ, u^3=n
  · obtain ⟨a,rfl⟩ := hc
    exact order_cube a
  obtain ⟨x,y,z,e⟩ := h
  by_cases hx : x=0
  · exact choose_two (x:=y) (y:=x) (z:=z) hc (by linear_combination e)
      (fun h => hc ⟨z,by rw [e,hx,h];ring⟩) (fun h => hc ⟨y,by rw [e,hx,h];ring⟩)
  by_cases hz : z=0
  · exact choose_two (x:=x) (y:=z) (z:=y) hc (by linear_combination e)
      hx (fun h => hc ⟨x,by rw [e,hz,h];ring⟩)
  exact choose_two hc e hx hz

#print axioms repeated
#print axioms ordered

end ThreeCubesResearch.Flex
