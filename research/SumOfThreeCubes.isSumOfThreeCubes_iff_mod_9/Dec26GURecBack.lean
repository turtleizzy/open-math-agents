import Dec26GURecState

/-! Integral inverse of the cubic recurrence on primitive rows, with
strict growth in the reverse direction. -/
namespace ThreeCubesResearch.GURec

namespace State

structure Strong (p : State ℤ) : Prop where
  valid : p.Valid
  pair : IsCoprime p.x p.y
  first : IsCoprime p.x (p.a*p.b)
  last : IsCoprime p.y (p.a*p.b)
  ordered : |p.y| ≤ |p.x|
  tall : |p.x|=1 ∨ p.a+1< |p.x|

variable {a b x y z m : ℤ}

private theorem grow (ha : 0<a) (hb : 4≤b) (eq : x*z=y^3+a*b)
    (ord : |z| ≤ |y|) (tall : |y|=1 ∨ a*b+1< |y|) :
    |y| < |x| ∧ a+1< |x| ∧ z≠0 := by
  have hab : 4*a≤a*b := by nlinarith only [mul_le_mul_of_nonneg_left hb ha.le]
  have ht : |y|^2< |x| * |z| := by
    rw [←abs_mul,eq]
    rcases tall with hy|hy
    · have h1 : -1 ≤ y^3 := by
        have : |y^3|=1 := by rw [abs_pow,hy,one_pow]
        linarith only [this,neg_le_abs (y^3)]
      rw [hy]
      nlinarith only [h1,le_abs_self (y^3+a*b),hab,show 1≤a by omega]
    · have ll : |y|^3 ≤ |y^3+a*b|+a*b := by
        have h := abs_add_le (y^3+a*b) (-(a*b))
        rw [add_neg_cancel_right,abs_pow,abs_neg,abs_of_pos (show 0<a*b by omega)] at h
        exact h
      have h1 : |y| ≤ |y|^2 := by
        nlinarith only [mul_nonneg (abs_nonneg y)
          (show 0≤ |y|-1 by omega)]
      nlinarith only [ll,hy,h1,mul_nonneg (sq_nonneg |y|) (show 0≤ |y|-2 by omega)]
  have lt : |y| < |x| := by
    by_contra! ge
    exact ht.not_ge (by rw [sq];exact mul_le_mul ge ord (abs_nonneg _) (abs_nonneg _))
  refine ⟨lt,?_,?_⟩
  · rcases tall with hy|hy
    · have h1 : -1 ≤ y^3 := by
        have : |y^3|=1 := by rw [abs_pow,hy,one_pow]
        linarith only [this,neg_le_abs (y^3)]
      have h2 := le_abs_self (y^3+a*b)
      rw [←eq,abs_mul] at h2
      nlinarith only [eq,h1,h2,hab,mul_le_mul_of_nonneg_left (ord.trans hy.le) (abs_nonneg x),
        show 1≤a by omega]
    omega
  · rintro rfl
    simp at ht
    exact ht.not_ge (sq_nonneg _)

theorem back (ha : 0<a) (hb : 4≤b) (h : Strong ⟨a*b,a*b*b,y,z,m⟩) :
    ∃ x l : ℤ, Strong ⟨a,b,x,y,l⟩ ∧ |y| < |x| ∧
      (State.mk a b x y l).next=⟨a*b,a*b*b,y,z,m⟩ := by
  have eq : m*y*z=a*b*b*y^3+z^3+a*b*(a*b*b) := h.valid
  have hz : IsCoprime z (a*b*b) := h.last.of_mul_right_right
  have hy : IsCoprime y (a*b) := h.first.of_mul_right_left
  have cp : IsCoprime y z := h.pair
  have d : a*b*b ∣ m*y-z^2 :=
    hz.symm.dvd_of_dvd_mul_right ⟨y^3+a*b,by linear_combination eq⟩
  obtain ⟨x,hx⟩ := d
  have ex : x*z=y^3+a*b := by
    apply mul_left_cancel₀ (show a*b*b≠0 by have : 0<b := (by omega);positivity)
    linear_combination eq-z*hx
  obtain ⟨lt,ht,nz⟩ := grow ha hb ex h.ordered h.tall
  have d' : y∣z+b*x^2 :=
    cp.dvd_of_dvd_mul_right ⟨m+b*x*y^2,by linear_combination b*x*ex-hx⟩
  obtain ⟨l,hl⟩ := d'
  have em : l*z-b*x*y^2=m := by
    have ny : y≠0 := by
      intro ey
      have ho : |z| ≤ |y| := h.ordered
      rw [ey,abs_zero] at ho
      exact (abs_pos.mpr nz).not_ge ho
    apply mul_left_cancel₀ ny
    linear_combination b*x*ex-hx-z*hl
  have xy : IsCoprime x y := by
    obtain ⟨i,j,hi⟩ := hy
    exact ⟨j*z,i-j*y^2,by linear_combination hi+j*ex⟩
  have hd : IsCoprime x (a*b) := by
    obtain ⟨i,j,hi⟩ := (show IsCoprime (y^3) (a*b) from hy.pow_left)
    exact ⟨i*z,j-i,by linear_combination hi+i*ex⟩
  refine ⟨x,l,⟨?_,xy,hd,hy,lt.le,Or.inr ht⟩,lt,?_⟩
  · dsimp [Valid]
    linear_combination ex-x*hl
  · dsimp [next]
    rw [show l*y-b*x^2=z by linear_combination -hl,em]

#print axioms back
end State
end ThreeCubesResearch.GURec
