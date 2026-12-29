import Dec29ICNFlexRatio

/-! At levels of 2-adic valuation one or two the marked coordinate is even. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section.Flex
open EisensteinResidual CubicJacobi

theorem even_iff (a : Eis) : 2∣a ↔ 2∣a.re ∧ 2∣a.im := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨⟨v.re,by rw [two_mul,two_mul,QuadraticAlgebra.re_add]⟩,
      ⟨v.im,by rw [two_mul,two_mul,QuadraticAlgebra.im_add]⟩⟩
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  exact ⟨⟨x,y⟩,by rw [two_mul];apply QuadraticAlgebra.ext <;>
    simp <;> omega⟩

theorem even_norm (a : Eis) : 2∣a ↔ 2∣a.norm := by
  rw [even_iff,norm_formula]
  have aux : ∀ x y : ZMod 2, x=0 ∧ y=0 ↔ x^2-x*y+y^2=0 := by decide +kernel
  have e := aux (a.re:ZMod 2) a.im
  rw [show (2:ℤ)=((2:ℕ):ℤ) by norm_num]
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd a.re 2,←ZMod.intCast_zmod_eq_zero_iff_dvd a.im 2,
    ←ZMod.intCast_zmod_eq_zero_iff_dvd (a.re^2-a.re*a.im+a.im^2) 2]
  push_cast
  exact e

theorem prime_two : Prime (2:Eis) := by
  refine ⟨by decide +kernel,?_,?_⟩
  · intro h
    have i := (even_iff 1).mp h.dvd
    exact (by decide +kernel : ¬2∣(1:Eis).re) i.1
  intro a b d
  rw [even_norm,map_mul] at d
  rw [even_norm,even_norm]
  exact Int.prime_two.dvd_or_dvd d

theorem cube_even_im (a : Eis) : 2∣(a^3).im := by
  have aux : ∀ x y : ZMod 2, x^2*y=x*y^2 := by decide +kernel
  have e : (a^3).im=3*(a.re^2*a.im-a.re*a.im^2) := by
    simp [pow_succ];ring
  rw [e]
  apply dvd_mul_of_dvd_right
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  exact sub_eq_zero.mpr (aux _ _)

theorem norm_even_im (u a b c : Eis) : 2∣(norm (2*u) a b c).im := by
  have h := (even_iff _).mp (norm_mod 2 u a b c)
  rw [QuadraticAlgebra.im_sub] at h
  exact (dvd_sub_left (cube_even_im a)).mp h.2

theorem line_mark {x y : ℤ} (h : ¬2∣x+y) {u : Eis} (hu : ¬2∣u)
    (t : Integral (2*u) (line x y) ((x+y:ℤ):Eis)) : 2∣y := by
  have d : ¬2∣((x+y:ℤ):Eis) := by rw [even_iff];simp [h]
  have q : 1<(2:Eis).norm := by decide +kernel
  obtain ⟨a,b,c,s,hs,e⟩ := unit_denominator prime_two q hu d t
  have f := congrArg QuadraticAlgebra.im e
  simp [line,root] at f
  have si := cube_even_im s
  have sr : ¬2∣(s^3).re := fun dr => hs (prime_two.dvd_of_dvd_pow
    ((even_iff _).mpr ⟨dr,si⟩))
  apply Or.resolve_right _ sr
  apply Int.prime_two.dvd_or_dvd
  rw [show y*(s^3).re=(x+y)*(norm (2*u) a b c).im-(x-y)*(s^3).im by linear_combination f]
  exact dvd_sub (dvd_mul_of_dvd_right (norm_even_im _ _ _ _) _)
    (dvd_mul_of_dvd_right si _)

def AtTwo (n : ℤ) : Prop := ∃ d m : ℤ, ¬2∣m ∧ (n=d^3*(2*m) ∨ n=d^3*(2^2*m))

theorem atTwo_of_small {n : ℤ} (h : 2∣n) (v : ¬8∣n) : AtTwo n := by
  obtain ⟨k,rfl⟩ := h
  by_cases d : 2∣k
  · obtain ⟨m,rfl⟩ := d
    exact ⟨1,m,by omega,.inr (by ring)⟩
  exact ⟨1,k,d,.inl (by ring)⟩

theorem Test.even {n x y : ℤ} (t : Test w n x y) (h : AtTwo n) (d : ¬2∣x+y) : 2∣y := by
  have i : Integral (n:Eis) (line x y) ((x+y:ℤ):Eis) := by
    apply clear (K:=K)
    · unfold line
      simp only [map_mul,map_add,map_intCast]
      push_cast
      exact t
    intro bad
    have v := congrArg QuadraticAlgebra.re bad
    simp at v
    exact d (by rw [v];exact dvd_zero _)
  obtain ⟨s,m,hm,e⟩ := h
  have hu : ¬2∣(m:Eis) := by rw [even_iff];simp [hm]
  rcases e with e|e
  · rw [e] at i
    push_cast at i
    exact line_mark d hu (cube_parameter i)
  rw [e] at i
  push_cast at i
  have n0 : (m:Eis)≠0 := fun h=>hu (by rw [h];exact dvd_zero _)
  exact line_mark d (fun j=>hu (prime_two.dvd_of_dvd_pow j))
    (square_parameter n0 (cube_parameter i))

theorem Both.even {n x y z : ℤ} (t : Both w n x y z) (h : AtTwo n)
    (d : 2∣x+y+z) : 2∣y := by
  by_cases a : 2∣x+y
  · by_cases b : 2∣z+y
    · omega
    exact Test.even t.2 h b
  exact Test.even t.1 h a

#print axioms Test.even
#print axioms Both.even
#print axioms prime_two
#print axioms line_mark
end ThreeCubesResearch.ICN.Section.Flex
