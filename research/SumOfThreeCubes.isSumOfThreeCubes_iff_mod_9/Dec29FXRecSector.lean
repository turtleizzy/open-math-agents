import Dec29FXRecEstimate

/-! Integral rows in the small-coordinate sector with a fourth-power
bound on the additive defect. No orientation of the same norm can
give an exact return at the same divisor on these rows. -/

namespace ThreeCubesResearch.FX.Rec

def norm (X Z : ℤ) := X^2-X*Z+Z^2

variable {a u n H Y A U V R T : ℤ}

theorem Big.close (b : Big H A U V) :
    H < V ∧ H*(A+U)+4*A*U < V := by
  have s := b.gap
  have a : 1 ≤ A := by have := b.a;have := b.h;omega
  have u : 1 ≤ U := by have := b.u;omega
  have q : 1 ≤ A*U := by nlinarith
  have z : A+U ≤ 2*A*U := by nlinarith
  have hp := b.h
  constructor
  · nlinarith only [s,q,hp,mul_le_mul_of_nonneg_left q hp.le]
  · nlinarith only [s,q,hp,mul_le_mul_of_nonneg_left q hp.le,mul_le_mul_of_nonneg_left z hp.le]

theorem gap_square (e : R^2=V^2-T) (t : 0 < |T|) : |V| ≤ |T| := by
  have z : (V+R)*(V-R)=T := by linear_combination -e
  have m : |V+R| * |V-R|=|T| := by rw [←abs_mul,z]
  have p := abs_nonneg (V+R)
  have q := abs_nonneg (V-R)
  have h : 0 < |V+R| := by
    by_contra! bad
    have : |V+R|=0 := by omega
    rw [this,zero_mul] at m
    omega
  have k : 0 < |V-R| := by
    by_contra! bad
    have : |V-R|=0 := by omega
    rw [this,mul_zero] at m
    omega
  have x := abs_add_le (V+R) (V-R)
  rw [show V+R+(V-R)=2*V by ring,abs_mul,show |(2:ℤ)|=2 by decide] at x
  have h1 : 1≤|V+R| := by omega
  have k1 : 1≤|V-R| := by omega
  nlinarith

theorem orient (b : Big H |a| |u| |Y|) :
    ¬ ∃ X Z : ℤ, X+Z=Y-a-u ∧ norm X Z = norm (Y+a) (a-u) := by
  rintro ⟨X,Z,q,h⟩
  unfold norm at h
  have e : (X-Z)^2=(Y+a+u)^2-4*a*u := by
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination 4*h - (X+Z+(Y-a-u))*q
  have p : 0 < |a| := by have := b.a;have := b.h;omega
  have t : 0 < |u| := by have := b.u;omega
  have v := gap_square e (by rw [abs_mul,abs_mul];positivity)
  rw [abs_mul,abs_mul,show |(4:ℤ)|=4 by decide] at v
  have j := abs_sub (Y+a+u) (a+u)
  rw [show Y+a+u-(a+u)=Y by ring] at j
  have z : 1 ≤ H := b.h
  have w : |a|+|u| ≤ H*(|a|+|u|) := by nlinarith
  linarith [abs_add_le a u,b.close.2]

theorem identity (Y a u : ℤ) :
    Y^3-(Y-a-u)*norm (Y+a) (a-u)=a^3+u^3+3*a*u*Y := by
  unfold norm
  ring

theorem small_coordinate (hn : 1 < |n|) (h : 0 < H) :
    ∃ Y d X Z : ℤ, Y^3-n=d*norm X Z ∧ H < |Y| ∧ H < |X+Z-d| ∧
      |X+Z-d|^4 ≤ 486*|Y| ∧ H*|Z|^3 < |Y|^2 ∧ H*|Y-d| < |Y| ∧
      ¬ ∃ X' Z' : ℤ, X'+Z'=d ∧ norm X' Z'=norm X Z := by
  obtain ⟨a,u,Y,x,y,e,_⟩ := large_cubic hn (factor H^2+|n|+H)
  have b := get_big h hn x y e
  refine ⟨Y,Y-a-u,Y+a,a-u,?_,b.close.1,?_,?_,?_,?_,orient b⟩
  · linear_combination identity Y a u - e
  · rw [show Y+a+(a-u)-(Y-a-u)=3*a by ring,abs_mul,show |(3:ℤ)|=3 by decide]
    have := b.a
    omega
  · rw [show Y+a+(a-u)-(Y-a-u)=3*a by ring,abs_mul,show |(3:ℤ)|=3 by decide]
    exact b.defect
  · have t : |a-u| ≤ 2*|u| := by have := b.u;have := abs_sub a u;have := abs_nonneg u;omega
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) t 3) h.le) b.small
  · rw [show Y-(Y-a-u)=a+u by ring]
    have t := mul_le_mul_of_nonneg_left (abs_add_le a u) h.le
    have q : 0≤4*|a| * |u| := by positivity
    linarith [b.close.2]

#print axioms gap_square
#print axioms orient
#print axioms identity
#print axioms small_coordinate

end ThreeCubesResearch.FX.Rec
