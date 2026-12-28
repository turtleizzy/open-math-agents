import Dec26GURecRows

/-! The reciprocal recurrence with signed coefficients and positive coordinates. -/
namespace ThreeCubesResearch.GUShanks
open GURec

structure Tall (p : State ℤ) : Prop where
  valid : p.Valid
  pair : IsCoprime p.x p.y
  first : IsCoprime p.x (p.a*p.b)
  last : IsCoprime p.y (p.a*p.b)
  pos : 0<p.y
  ordered : p.y≤p.x
  grow : p.x=1 ∧ 0<p.a ∨ |p.a|<p.x

variable {A B x y z m : ℤ}

private theorem large (An : A≠0) (h : Tall ⟨A,A*B,y,z,m⟩) (ex : x*z=y^3+A) :
    y^2<x ∧ |A|<x := by
  have hy : 0<z := h.pos
  have ord : z≤y := h.ordered
  rcases (show y=1 ∧ 0<A ∨ |A|<y from h.grow) with ⟨rfl,hA⟩|hA
  · have hz : z=1 := by omega
    rw [hz,mul_one] at ex
    rw [ex,abs_of_pos hA]
    constructor <;> nlinarith
  have hy' : 0<y := hy.trans_le ord
  have ne : z<y := by
    by_contra! hh
    have e : y=z := by omega
    have cp : IsCoprime y z := h.pair
    have z1 : z=1 := by
      subst y
      rcases Int.isUnit_iff.mp (cp.isUnit_of_dvd (dvd_refl _)) with h|h <;> omega
    have posA := abs_pos.mpr An
    omega
  have hx : y^2<x := by
    by_contra! lo
    have bd : x*z≤y^2*(y-1) :=
      (mul_le_mul_of_nonneg_right lo hy.le).trans
        (mul_le_mul_of_nonneg_left (by omega) (sq_nonneg _))
    have low : -y<A := by linarith [neg_le_abs A]
    nlinarith [mul_nonneg (show 0≤y-1 by omega) hy'.le]
  exact ⟨hx,by nlinarith [mul_nonneg (show 0≤y-1 by omega) hy'.le]⟩

theorem back (na : A≠0) (nb : B≠0) (h : Tall ⟨A,A*B,y,z,m⟩) :
    ∃ x l : ℤ, l*x*y=B*x^3+y^3+A ∧ x*z=y^3+A ∧
      l*y=B*x^2+z ∧ l*z-B*x*y^2=m ∧
      IsCoprime x y ∧ IsCoprime x A ∧ y^2<x ∧ |A|<x := by
  have eq : m*y*z=A*B*y^3+z^3+A*(A*B) := h.valid
  have hz : IsCoprime z (A*B) := h.last.of_mul_right_right
  have hy : IsCoprime y A := h.first.of_mul_right_left
  have cp : IsCoprime y z := h.pair
  have d : A*B∣m*y-z^2 :=
    hz.symm.dvd_of_dvd_mul_right ⟨y^3+A,by linear_combination eq⟩
  obtain ⟨x,hx⟩ := d
  have ex : x*z=y^3+A := by
    apply mul_left_cancel₀ (mul_ne_zero na nb)
    linear_combination eq-z*hx
  have dl : y∣z+B*x^2 :=
    cp.dvd_of_dvd_mul_right ⟨m+B*x*y^2,by linear_combination B*x*ex-hx⟩
  obtain ⟨l,hl⟩ := dl
  have em : l*z-B*x*y^2=m := by
    have ny : 0<y := lt_of_lt_of_le h.pos h.ordered
    apply mul_left_cancel₀ ny.ne'
    linear_combination B*x*ex-hx-z*hl
  have xy : IsCoprime x y := by
    obtain ⟨i,j,hi⟩ := hy
    exact ⟨j*z,i-j*y^2,by linear_combination hi+j*ex⟩
  have xd : IsCoprime x A := by
    obtain ⟨i,j,hi⟩ := (show IsCoprime (y^3) A from hy.pow_left)
    exact ⟨i*z,j-i,by linear_combination hi+i*ex⟩
  exact ⟨x,l,by linear_combination ex-x*hl,ex,by linear_combination -hl,em,
    xy,xd,large na h ex⟩

variable {a b : ℤ}

theorem step (na : a≠0) (nb : b≠0) (h : Tall ⟨a*b,a*b*b,y,z,m⟩) :
    ∃ x l : ℤ, Tall ⟨a,b,x,y,l⟩ ∧ y^2<x ∧
      (State.mk a b x y l).next=⟨a*b,a*b*b,y,z,m⟩ := by
  obtain ⟨x,l,eq,_,ht,em,cp,cx,lt,bd⟩ := back (mul_ne_zero na nb) nb h
  have py : 0<y := lt_of_lt_of_le h.pos h.ordered
  have ord : y≤x := by nlinarith [mul_nonneg py.le (show 0≤y-1 by omega)]
  have ba : |a|≤|a*b| := by
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _)
      (show 1 ≤ |b| by have h0 := abs_pos.mpr nb; omega)
  refine ⟨x,l,⟨eq,cp,cx,h.first.of_mul_right_left,py,ord,.inr (lt_of_le_of_lt ba bd)⟩,lt,?_⟩
  dsimp [State.next]
  rw [show l*y-b*x^2=z by linear_combination ht,em]

#print axioms back
#print axioms step
end ThreeCubesResearch.GUShanks
