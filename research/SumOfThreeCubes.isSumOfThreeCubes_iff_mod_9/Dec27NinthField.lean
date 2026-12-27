import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! A geometric progression at infinity has primitive ninth-root ratio away from three. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {K : Type*} [Field K] {x y z : K}

/-- The point at infinity is on the conic of geometric progressions. -/
theorem units (f : x^3+y^3+z^3=0) (c : y^2=x*z)
    (h : ¬(x=0 ∧ y=0 ∧ z=0)) : x≠0 ∧ y≠0 ∧ z≠0 := by
  have hy : y≠0 := by
    rintro rfl
    rw [show (0:K)^2=0 by simp] at c
    rcases mul_eq_zero.mp c.symm with hx|hz
    · simp [hx] at f
      exact h ⟨hx,rfl,f⟩
    simp [hz] at f
    exact h ⟨f,rfl,hz⟩
  have p := mul_ne_zero_iff.mp (show x*z ≠ 0 by rw [← c];exact pow_ne_zero _ hy)
  exact ⟨p.1,hy,p.2⟩

theorem ninth (p3 : (3:K)≠0) {r : K} (f : r^6+r^3+1=0) : orderOf r=9 := by
  have n : r^9=1 := by linear_combination (r^3-1)*f
  have th : r^3≠1 := by intro e;apply p3;linear_combination f-(r^3+2)*e
  exact orderOf_eq_prime_pow (p:=3) (n:=1) th n

theorem root (f : x^3+y^3+z^3=0) (c : y^2=x*z) (hz : z≠0) :
    (y/z)^6+(y/z)^3+1=0 := by
  have e : y^6+y^3*z^3+z^6=0 := by
    rw [show y^6=(y^2)^3 by ring,c]
    linear_combination z^3*f
  field_simp
  linear_combination e

theorem split {p : ℕ} [Fact p.Prime] (p3 : (3:ZMod p)≠0)
    {a b c : ZMod p} (f : a^3+b^3+c^3=0) (g : b^2=a*c)
    (h : ¬(a=0 ∧ b=0 ∧ c=0)) : 9 ∣ p-1 := by
  obtain ⟨_,u,v⟩ := units f g h
  have o := ninth p3 (root f g v)
  exact o ▸ ZMod.orderOf_dvd_card_sub_one (div_ne_zero u v)

#print axioms split

end ThreeCubesResearch.Ninth
