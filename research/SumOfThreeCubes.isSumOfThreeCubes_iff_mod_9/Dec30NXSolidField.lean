import Dec30NXSolidCong
import Dec26Image63Split

/-! When N is a noncube it generates all multiplicative classes modulo cubes. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {p : ℕ} [hp : Fact p.Prime] {n : ℤ}

theorem split (h : ¬At p n) : p%3=1 := by
  have z : (n:ZMod p)≠0 := by
    intro i
    exact h ⟨0,by simp [i]⟩
  by_contra j
  obtain ⟨a,b,e⟩ : ∃ a b : ℕ, 3*a=(p-1)*b+1 := by
    have k := hp.out.two_le
    by_cases f : p%3=0
    · exact ⟨p/3,1,by omega⟩
    exact ⟨(2*p-1)/3,2,by omega⟩
  exact h ⟨(n:ZMod p)^a,by rw [←pow_mul,mul_comm a,e,pow_add,pow_mul,
    ZMod.pow_card_sub_one_eq_one z,one_pow,one_mul,pow_one]⟩

theorem roots (h : ¬At p n) :
    ∃ s : ZMod p, s^2+s+1=0 ∧ 2*s+1≠0 := by
  have g := split h
  have l := hp.out.two_le
  obtain ⟨x,i⟩ := PrimeImage.field_generator p
  let a := (p-1)/3
  have u : IsPrimitiveRoot (x^a) 3 := i.pow (by omega) (by unfold a; omega)
  have t : (x^a)^2+x^a+1=0 := by
    linear_combination CubicFrobenius.third u.pow_eq_one (u.ne_one (by decide))
  refine ⟨_,t,fun e => ?_⟩
  have k : (3:ZMod p)≠0 := by
    have d : ¬(p:ℤ)∣3 := by
      intro b
      have q := Nat.le_of_dvd (by decide : 0<3) (show p∣3 by exact_mod_cast b)
      omega
    simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) p).mp d
  apply k
  linear_combination 4*t-(2*x^a+1)*e

theorem axis (h : ¬At p n) {b : ZMod p} (i : b≠0) :
    ∃ y : ZMod p, y^3=b ∨ (n:ZMod p)*y^3=b ∨ (n:ZMod p)^2*y^3=b := by
  have a := split h
  have q := hp.out.two_le
  let : NeZero (p-1) := ⟨by omega⟩
  obtain ⟨g,s⟩ := PrimeImage.field_generator p
  have v := (s.isUnit (by omega)).ne_zero
  have z : (n:ZMod p)≠0 := fun e => h ⟨0,by simp [e]⟩
  obtain ⟨j,_,e⟩ := s.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one z)
  obtain ⟨l,_,t⟩ := s.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one i)
  have k : ¬3∣j := by
    rintro ⟨u,rfl⟩
    exact h ⟨g^u,by rw [←pow_mul,mul_comm u,e]⟩
  obtain ⟨r,w,f⟩ : ∃ r : ℕ, (r=0 ∨ r=1 ∨ r=2) ∧ (j*r)%3=l%3 := by
    have a : (j*2)%3=(j+j)%3 := by rw [mul_two]
    by_cases u : l%3=0
    · exact ⟨0,.inl rfl,by simp [u]⟩
    by_cases y : l%3=j%3
    · exact ⟨1,.inr (.inl rfl),by simp [y]⟩
    have j1 : j%3=1 ∨ j%3=2 := by omega
    have l1 : l%3=1 ∨ l%3=2 := by omega
    exact ⟨2,.inr (.inr rfl),by rcases j1 with ij|ij <;> rcases l1 with il|il <;> omega⟩
  let y := g^(l/3)/g^(j*r/3)
  have k : (n:ZMod p)^r*y^3=b := by
    unfold y
    rw [←e,div_pow,←pow_mul,←pow_mul,←pow_mul,←mul_div_assoc,
      div_eq_iff (pow_ne_zero _ v),←t,←pow_add,←pow_add]
    congr 1
    omega
  refine ⟨y,?_⟩
  rcases w with rfl|rfl|rfl
  · exact .inl (by simpa using k)
  · exact .inr (.inl (by simpa using k))
  exact .inr (.inr k)

#print axioms split
#print axioms roots
#print axioms axis

end Solid

end ThreeCubesResearch.NX
