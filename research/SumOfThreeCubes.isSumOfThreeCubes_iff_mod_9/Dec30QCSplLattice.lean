import Dec30QCSplSeed

/-! A lattice of index l contains a point of norm 5l. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

structure Lift (l q c r : ℤ) : Prop where
  alpha : l^3 ∣ c-q*r
  root : l^3 ∣ r^2+r+4

theorem Data.lift (s : Data l q c) : ∃ r, Lift l q c r := by
  obtain ⟨u,v,e⟩ := s.cop.pow_right (n:=3)
  let r := c*u
  have d : l^3 ∣ c-q*r := ⟨c*v,by unfold r; linear_combination -c*e⟩
  refine ⟨r,d,?_⟩
  obtain ⟨w,f⟩ := d
  apply ((s.cop.symm.pow_left (m:=3)).pow_right (n:=2)).dvd_of_dvd_mul_left
  refine ⟨5-w*(c+q*r+q),?_⟩
  have t := s.eq
  unfold norm at t
  linear_combination t-(c+q*r+q)*f

theorem lattice_eq (h : r^2+r+4=l*d) (x y : ℤ) :
    norm (l*x+r*y) y=l*(l*x^2+(2*r+1)*x*y+d*y^2) := by
  unfold norm
  linear_combination y^2*h

theorem Lift.short (s : Data l q c) (h : Lift l q c r) :
    ∃ a b, norm a b=5*l ∧ l ∣ a-r*b := by
  obtain ⟨d,e⟩ := (dvd_pow_self l (by decide : 3 ≠ 0)).trans h.root
  have g : 4*l*d-(2*r+1)^2=15 := by linear_combination -4*e
  obtain ⟨x,y,m⟩ := reduce s.pos g
  have p := lattice_eq e x y
  rcases m with u|u
  · have i := discrim_eq (l*x+r*y) y
    rw [p,u,mul_one] at i
    exact False.elim (s.no_small _ _ i.symm)
  rw [u,mul_comm l (5:ℤ)] at p
  exact ⟨l*x+r*y,y,p,⟨x,by ring⟩⟩

#print axioms Data.lift
#print axioms Lift.short

end Spl

end ThreeCubesResearch.QC
