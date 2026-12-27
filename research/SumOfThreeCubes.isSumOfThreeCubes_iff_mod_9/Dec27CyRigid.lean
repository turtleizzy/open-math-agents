import Dec27CyCombine

/-! An obstruction to a linear search at every level divisible by three exactly once. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {r : ℝ} {n a b : ℤ} {A B C : Vec ℤ}
variable {x y z d : ℤ} {U V W : Vec ℤ}

theorem Once.noncube (h : Once n) : ReciprocalPlane.Noncube n := by
  rintro k e
  have d := h.divides
  rw [e] at d
  obtain ⟨q,hq⟩ := Int.prime_three.dvd_of_dvd_pow d
  exact h.unit ⟨3*q^3,by rw [e,hq];ring⟩

theorem Once.rigid (h : Once n) (hr : r^3=n)
    (ha : a≠0) (hb : b≠0) (hd : d≠0)
    (hx : 3*a*b^2*N n A=d*x) (hy : 3*a^2*b*N n B=d*y) (hz : N n C=d*z)
    (ux : ¬3∣x) (uy : ¬3∣y) (uz : ¬3∣z)
    (hf : Affine (form r a b A B C) (form r a b U V W)) :
    U=null ∧ V=null ∧ W=null := by
  have h1 := hf.coeff.1
  rw [standard hr] at h1
  obtain ⟨p,q,e⟩ := read_zero h.noncube hr ha hb h1
  obtain ⟨u,v,w⟩ := hf.middle_zero h.noncube hr ha hb
  refine clear h.noncube h hd (m:=1) (e:=3*a*b) (by positivity) (by positivity)
    one_ne_zero (by ring) hx hy (by rw [one_mul];exact hz) ux uy uz p q ?_ u v ?_
  · unfold defect at e
    linear_combination e
  unfold middle at w
  linear_combination w

#print axioms Once.rigid

end
end ThreeCubesResearch.CycleMatrix
