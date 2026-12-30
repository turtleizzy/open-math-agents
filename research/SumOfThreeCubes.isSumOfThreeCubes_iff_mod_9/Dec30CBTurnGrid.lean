import Dec30CBTurnOrbit

/-! An exact Pell-orbit test and the resulting primitive grid with simultaneous local cubes. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Turn

namespace Anchor

variable {w : ℤ} {p : Anchor w} {e f : p.Sol}

theorem side (p : Anchor w) : IsCoprime p.c w ∧ Local w p.c := by
  rcases p.cw with ⟨i,j⟩|⟨i,j⟩
  · exact ⟨⟨1,-i,by linear_combination j⟩,away ⟨i,j⟩ p.tri⟩
  have t : Local w (-p.c) := away ⟨-i,by linear_combination -j⟩ p.tri
  exact ⟨⟨-1,i,by linear_combination -j⟩,by simpa using t.neg⟩

theorem G_unit (p : Anchor w) (e : p.Sol) : IsCoprime (p.G e) w := by
  obtain ⟨a,b⟩ := Int.modEq_iff_dvd.mp (p.split e).2
  rw [show p.G e=p.scalar e+a*w by linear_combination b]
  exact (p.scalar_unit e).add_mul_right_left a

theorem Test.full (t : p.Test e) (r : ready e.x e.y) : p.Lands e := by
  obtain ⟨a,b,c⟩ := p.mod_nine e r
  obtain ⟨f,g⟩ := p.split e
  have lf : Local w (p.F e) := by
    obtain ⟨i,j⟩ := Int.modEq_iff_dvd.mp f
    apply (t.2.change f).lift p.tri
    rw [show p.F e=p.scalar e+i*w by linear_combination j]
    exact (p.scalar_unit e).add_mul_right_left i
  have lg := (t.2.change g).lift p.tri (p.G_unit e)
  have la : Local w (p.left e) := (p.aw.mul lf).mul lg
  have lb : Local w (p.middle e) := by unfold middle;rw [sq];exact p.bw.mul (lf.mul lf)
  have lc : Local w (p.right e) := by unfold right;rw [sq];exact p.side.2.mul (lg.mul lg)
  exact ⟨⟨by omega,(three a).crt la p.tri⟩,⟨by omega,(three b).crt lb p.tri⟩,
    by omega,(three c).crt lc p.tri⟩

/-- A positive test needs only the first power of the chosen unit or its inverse. -/
theorem Test.first (t : p.Test e) : p.Lands e ∨ p.Lands e⁻¹ := by
  obtain ⟨f,i,h,r⟩ := t.orient
  have z := h.full r
  rcases i with rfl|rfl
  · exact .inl z
  exact .inr z

theorem iff_test (j : Pell.IsFundamental e) :
    (∃ f : p.Sol, p.Lands f) ↔ p.Test e := by
  constructor
  · rintro ⟨f,h⟩
    exact Test.generator j h.test
  intro h
  rcases h.first with i|i
  · exact ⟨_,i⟩
  exact ⟨_,i⟩

theorem Test.mixed (t : p.Test e) :
    ∃ a b c d, Mixed (3*w) a b c d ∧ Full (3*w) a b c d := by
  obtain ⟨f,-,g,r⟩ := t.orient
  obtain ⟨l,m,h⟩ := g.full r
  have z := p.orbit f
  have dn : p.bottom f≠0 := by
    intro i
    have v := z.cube
    rw [i,zero_pow (by decide : (3:ℕ)≠0)] at v
    exact mul_ne_zero (mul_ne_zero l.1 m.1) h.1 v
  have c3 : IsCoprime (p.right f) 3 := by
    obtain ⟨k,i⟩ := (p.mod_nine f r).2.2
    exact ⟨1,-3*k,by linear_combination i⟩
  have cw : IsCoprime (p.right f) w := p.side.1.mul_left (p.G_unit f).pow_left
  obtain ⟨i,j,k⟩ := c3.mul_right cw
  rcases p.signs with cp|⟨_,cn,wp⟩
  case inr =>
    have b : p.G f≠0 := by intro t;apply dn;unfold bottom;rw [t];ring
    have v : p.right f < 0 := mul_neg_of_neg_of_pos cn (sq_pos_of_ne_zero b)
    have rr : Row (3*w) (p.right f) (p.middle f) (p.left f) (p.bottom f) :=
      ⟨by linear_combination z.level,by linear_combination z.cube⟩
    have y : Primitive (p.right f) (p.middle f) (p.left f) :=
      ⟨i+j,j,j,by linear_combination k+j*z.level⟩
    obtain ⟨x,y,u,i,j⟩ := full_sign rr y ⟨h,m,l⟩ v (by have := z.level;omega)
    exact ⟨x,y,u,_,i,j⟩
  have neg : p.middle f * p.right f < 0 := by
    have a : p.F f≠0 := by intro i;apply dn;unfold bottom;rw [i];ring
    have b : p.G f≠0 := by intro i;apply dn;unfold bottom;rw [i];ring
    rw [show p.middle f*p.right f=p.b*p.c*(p.F f*p.G f)^2 by unfold middle right;ring]
    exact mul_neg_of_neg_of_pos cp (sq_pos_of_ne_zero (mul_ne_zero a b))
  rcases lt_or_ge (p.right f*p.bottom f) 0 with u|u
  · exact ⟨_,_,_,_,⟨z,⟨j,j,i+j,by linear_combination k+j*z.level⟩,dn,u⟩,l,m,h⟩
  have v : p.middle f*p.bottom f < 0 := by
    by_contra! q
    have d := mul_neg_of_neg_of_pos neg (sq_pos_of_ne_zero dn)
    have a := mul_nonneg q u
    linarith only [a,d]
  refine ⟨p.left f,p.right f,p.middle f,p.bottom f,⟨⟨?_,?_⟩,⟨j,i+j,j,?_⟩,dn,v⟩,l,h,m⟩
  · linear_combination z.level
  · linear_combination z.cube
  linear_combination k+j*z.level

theorem Test.grid {n : ℤ} (t : p.Test e) (i : n=3*w ∨ n= -(3*w)) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  obtain ⟨a,b,c,d,k,l⟩ := t.mixed
  rw [←scale_one] at l ⊢
  have q := l.tripled (dvd_mul_right _ _)
  have := p.cls
  rcases i with rfl|rfl
  · exact local_grid_of (by omega) k q
  exact local_grid_of (by omega) k.minus (by rw [mul_neg];exact q.minus)

#check iff_test
#print axioms iff_test
#print axioms Test.grid

end Anchor

end Turn

end ThreeCubesResearch.Bridge
