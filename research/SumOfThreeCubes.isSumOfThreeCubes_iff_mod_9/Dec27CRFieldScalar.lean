import Dec26MAHallSum

/-! In a split residue field every scalar is a product of two values of
the binary cubic, provided the coefficient is nonzero. -/

namespace ThreeCubesResearch.CRSplit.Full
open MAHall

variable {p : ℕ} [Fact p.Prime]

private theorem seven_products :
    ∀ u : ZMod 7, ∃ x y t : ZMod 7, (x^3+y^3)*(1+t^3)=u := by decide +kernel

private theorem products (u : ZMod p) :
    ∃ x y t : ZMod p, (x^3+y^3)*(1+t^3)=u := by
  by_cases h : p=7
  · subst p;exact seven_products u
  obtain ⟨x,y,he⟩ := two_cubes h u
  exact ⟨x,y,0,by simp [he]⟩

theorem scalar_product (sp : p%3=1) {a : ZMod p} (na : a≠0) (u : ZMod p) :
    ∃ x y z t : ZMod p, (x^3-a*y^3)*(z^3-a*t^3)=u := by
  by_cases h : ∃ r : ZMod p, r^3=a
  · obtain ⟨r,hr⟩ := h
    obtain ⟨x,y,t,he⟩ := products u
    have nr : r≠0 := fun e => na (by rw [←hr,e];simp)
    have hh (v : ZMod p) : a*(-v/r)^3= -v^3 := by
      rw [div_pow,←hr];field_simp
    refine ⟨x,-y/r,1,-t/r,?_⟩
    rw [hh,hh,sub_neg_eq_add,sub_neg_eq_add,one_pow,he]
  by_cases nu : u=0
  · exact ⟨0,0,1,0,by simp [nu]⟩
  let m := p/3
  have p2 := (Fact.out : p.Prime).two_le
  have hp : p-1=3*m := by unfold m;omega
  have hm : 0<m := by omega
  let w := a^m
  have nw : w≠1 := fun e => h (cube_of_pow hp hm e)
  have root (x : ZMod p) (hx : x≠0) : (x^m)^3=1 := by
    rw [←pow_mul,mul_comm,←hp,ZMod.pow_card_sub_one_eq_one hx]
  have rt : w^3=1 := root a na
  have eqn : w^2+w+1=0 :=
    (mul_eq_zero.mp (show (w-1)*(w^2+w+1)=0 by
      linear_combination rt)).resolve_left (sub_ne_zero.mpr nw)
  have j : (u^m-1)*(u^m-w)*(u^m-w^2)=0 := by
    linear_combination root u nu - ((u^m)^2-u^m)*eqn + (u^m-1)*rt
  rcases mul_eq_zero.mp j with tw|e
  · rcases mul_eq_zero.mp tw with e|e
    · obtain ⟨x,hx⟩ := cube_of_pow hp hm (sub_eq_zero.mp e)
      exact ⟨x,0,1,0,by simp [hx]⟩
    have hh : (u/a)^m=1 := by
      rw [div_pow,sub_eq_zero.mp e,div_self (pow_ne_zero _ na)]
    obtain ⟨x,hx⟩ := cube_of_pow hp hm hh
    refine ⟨0,-x,1,0,?_⟩
    linear_combination (eq_div_iff na).mp hx
  have hh : (u/a^2)^m=1 := by
    rw [div_pow,sub_eq_zero.mp e,show w^2=(a^2)^m by
      unfold w;rw [←pow_mul,mul_comm,pow_mul],div_self (pow_ne_zero _ (pow_ne_zero _ na))]
  obtain ⟨x,hx⟩ := cube_of_pow hp hm hh
  exact ⟨0,x,0,1,by linear_combination (eq_div_iff (pow_ne_zero _ na)).mp hx⟩

#print axioms scalar_product

end ThreeCubesResearch.CRSplit.Full
