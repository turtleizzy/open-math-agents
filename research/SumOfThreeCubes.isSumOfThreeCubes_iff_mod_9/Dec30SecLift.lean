import Dec30SecDivisors

/-! A second equation for the inverse that specializes at primes dividing the level. -/
namespace ThreeCubesResearch.SecantMap

set_option maxHeartbeats 850000

def tail {R : Type*} [CommRing R] (n s l u z w : R) :=
  2*(4*n-s^3)-6*u*z^2+
  (9*l*s^2+10*n-3*s^3-12*u^2*z-12*u*z^2)*w+
  (10*u^3+9*l*s^2+3*s^3-6*u^2*z)*w^2

def refined {R : Type*} [CommRing R] (n s l u z w : R) :=
  tail n s l u z w+top s u*w^3

def clearTail {R : Type*} [CommRing R] (n s l u a b c d : R) :=
  (2*(4*n-s^3)*b^2-6*u*a^2)*d^2+
  ((9*l*s^2+10*n-3*s^3)*b^2-12*u^2*a*b-12*u*a^2)*c*d+
  ((10*u^3+9*l*s^2+3*s^3)*b^2-6*u^2*a*b)*c^2

theorem expand {R : Type*} [Field R] (n s l u a b c d : R) (hb : b≠0) (hd : d≠0) :
    b^2*d^3*refined n s l u (a/b) (c/d) =
      d*clearTail n s l u a b c d+top s u*b^2*c^3 := by
  unfold refined tail clearTail
  field_simp

theorem refines (n s l u z : ℚ) (hn : n≠0) :
    n^3*refined n s l u z (z^3/n)=fiber n s l u z := by
  unfold refined tail top fiber
  field_simp
  ring

theorem clear_pair {n s l u : ℤ} {z w : ℚ}
    (hv : z^3=n*w) (hr : refined (n:ℚ) s l u z w=0) :
    z.num^3*(w.den:ℤ)=n*w.num*(z.den:ℤ)^3 ∧
    (w.den:ℤ)*clearTail n s l u z.num z.den w.num w.den+
      top s u*(z.den:ℤ)^2*w.num^3=0 := by
  have hb : (z.den:ℚ)≠0 := by exact_mod_cast z.den_ne_zero
  have hd : (w.den:ℚ)≠0 := by exact_mod_cast w.den_ne_zero
  constructor
  · have h : (z.num:ℚ)^3*(w.den:ℚ)=(n:ℚ)*w.num*(z.den:ℚ)^3 := by
      have he : ((z.num:ℚ)/z.den)^3=(n:ℚ)*((w.num:ℚ)/w.den) := by
        rw [Rat.num_div_den,Rat.num_div_den,hv]
      field_simp at he
      linear_combination he
    exact_mod_cast h
  have h := (expand (n:ℚ) s l u z.num z.den w.num w.den hb hd).symm
  rw [Rat.num_div_den,Rat.num_div_den,hr,mul_zero] at h
  unfold top clearTail at h ⊢
  exact_mod_cast h

#print axioms clear_pair

end ThreeCubesResearch.SecantMap
