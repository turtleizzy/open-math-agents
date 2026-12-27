import Dec26MAHallSum

/-! Sums of a cube and twice a cube. When two is a noncube,
failure at four would propagate the cube class by addition of two. -/
namespace ThreeCubesResearch.CubicReturn.Line
open MAHall

variable {p m : ℕ} [Fact p.Prime]

def classes (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ n : ZMod p, (∃ x, x^3=n) ∨ (∃ x, 2*x^3=n) ∨ (∃ x, 4*x^3=n)

theorem classify (hp : p-1=3*m) (hm : 0<m)
    (h : ¬∃ x : ZMod p, x^3=2) : classes p := by
  have ny : (2:ZMod p)≠0 := by
    intro e
    exact h ⟨0,by simp [e]⟩
  intro n
  by_cases hn : n=0
  · exact Or.inl ⟨0,by simp [hn]⟩
  let t := (2:ZMod p)^m
  have one : t≠1 := fun e => h (cube_of_pow hp hm e)
  have root (x : ZMod p) (hx : x≠0) : (x^m)^3=1 := by
    rw [←pow_mul,mul_comm,←hp,ZMod.pow_card_sub_one_eq_one hx]
  have rt : t^3=1 := root 2 ny
  have eqn : t^2+t+1=0 := by
    apply (mul_eq_zero.mp (show (t-1)*(t^2+t+1)=0 by
      linear_combination rt)).resolve_left (sub_ne_zero.mpr one)
  have j : (n^m-1)*(n^m-t)*(n^m-t^2)=0 := by
    linear_combination root n hn - ((n^m)^2-n^m)*eqn
      + (n^m-1)*rt
  rcases mul_eq_zero.mp j with a|b
  · rcases mul_eq_zero.mp a with e|e
    · exact Or.inl (cube_of_pow hp hm (sub_eq_zero.mp e))
    right;left
    have hh : (n/2)^m=1 := by
      rw [div_pow,sub_eq_zero.mp e,div_self (pow_ne_zero _ ny)]
    obtain ⟨x,hx⟩ := cube_of_pow hp hm hh
    exact ⟨x,by rw [hx];field_simp⟩
  right;right
  have f : (4:ZMod p)≠0 := by rw [show (4:ZMod p)=2^2 by norm_num];exact pow_ne_zero 2 ny
  have hh : (n/4)^m=1 := by
    rw [div_pow,sub_eq_zero.mp b,show t^2=(4:ZMod p)^m by
      unfold t;rw [←pow_mul,mul_comm,pow_mul];norm_num,div_self (pow_ne_zero _ f)]
  obtain ⟨x,hx⟩ := cube_of_pow hp hm hh
  exact ⟨x,by rw [hx];field_simp⟩

theorem four (cl : classes p) (h : ¬∃ x : ZMod p, x^3=2) :
    ∃ x y : ZMod p, x^3+2*y^3=4 := by
  by_contra bad
  have step {u : ZMod p} (a : ∃ x, x^3=u-2) (b : ∃ y, y^3=u) :
      ∃ z, z^3=u+2 := by
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,hy⟩ := b
    rcases cl (u+2) with ok | ⟨w,hw⟩ | ⟨w,hw⟩
    · exact ok
    · exact (bad ⟨-x,w,by linear_combination hw-hx⟩).elim
    by_cases ne : w=0
    · exact ⟨0,by simpa [ne] using hw⟩
    exact (bad ⟨y/w,1/w,by field_simp;linear_combination hy-hw⟩).elim
  have all (i : ℕ) : (∃ x : ZMod p, x^3=2*i+1-2) ∧ (∃ y : ZMod p, y^3=2*i+1) := by
    induction i with
    | zero => exact ⟨⟨-1,by push_cast;ring⟩,⟨1,by push_cast;ring⟩⟩
    | succ i ih =>
      push_cast
      rw [show 2*((i:ZMod p)+1)+1-2=2*i+1 by ring,
        show 2*((i:ZMod p)+1)+1=2*i+1+2 by ring]
      exact ⟨ih.2,step ih.1 ih.2⟩
  have ne : (2:ZMod p)≠0 := fun e => h ⟨0,by simp [e]⟩
  obtain ⟨x,hx⟩ := (all ((2:ZMod p)⁻¹).val).2
  rw [ZMod.natCast_zmod_val,mul_inv_cancel₀ ne] at hx
  exact h ⟨x,by linear_combination hx⟩

private theorem not7 : ¬∃ r : ZMod 7, r^3=2 := by decide +kernel
private theorem val2 : ∀ z : ZMod 2, z^3+2*0^3=z := by decide +kernel
private theorem val3 : (2:ZMod 3)^3=2 := by decide +kernel

theorem weighted (p : ℕ) [Fact p.Prime] (n : ZMod p) :
    ∃ x y : ZMod p, x^3+2*y^3=n := by
  by_cases e : ∃ r : ZMod p, r^3=2
  · have h7 : p≠7 := by
      intro t
      subst p
      exact not7 e
    obtain ⟨r,hr⟩ := e
    obtain ⟨x,y,hxy⟩ := two_cubes h7 n
    by_cases hr0 : r=0
    · have hp : p.Prime := Fact.out
      have hd : p∣2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa [hr0] using hr.symm)
      have hp2 : p=2 := by have := Nat.le_of_dvd (by decide) hd;have := hp.two_le;omega
      subst p
      exact ⟨n,0,val2 n⟩
    exact ⟨x,y/r,by rw [div_pow,←hr];field_simp;linear_combination hxy⟩
  have hp : p.Prime := Fact.out
  have h2 := hp.two_le
  have h3 : p≠3 := by
    intro he
    subst p
    exact e ⟨2,val3⟩
  have hn : p%3≠0 := by
    intro t
    exact h3 ((hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero t)).resolve_left (by decide)).symm
  by_cases m1 : p%3=1
  · have cl := classify (m:=p/3) (by omega : p-1=3*(p/3)) (by omega) e
    rcases cl n with ⟨x,hx⟩ | ⟨x,hx⟩ | ⟨x,hx⟩
    · exact ⟨x,0,by simpa using hx⟩
    · exact ⟨0,x,by simpa using hx⟩
    obtain ⟨y,z,h⟩ := four cl e
    exact ⟨y*x,z*x,by linear_combination x^3*h+hx⟩
  by_cases z : n=0
  · exact ⟨0,0,by simp [z]⟩
  refine ⟨n^((2*p-1)/3),0,?_⟩
  rw [←pow_mul,show (2*p-1)/3*3=(p-1)*2+1 by omega,pow_add,pow_mul,
    ZMod.pow_card_sub_one_eq_one z]
  simp

#print axioms weighted
end ThreeCubesResearch.CubicReturn.Line
