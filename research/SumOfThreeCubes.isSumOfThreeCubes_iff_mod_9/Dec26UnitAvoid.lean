import Dec26PrimitiveBad

/-! Common content at split primes as well as inert primes.
Under a shear the obstruction is fixed. At most two parameters
can give a vanishing coefficient vector on the cubic residue. -/
namespace ThreeCubesResearch.PrimitiveLift

variable {F : Type*} [Field F] {n L A H C δ t r z w : F}

structure Collision (n L A H C t z : F) : Prop where
  root : z^3=n
  first : -2*z*A-z^2*(H+2*t*A)+z^3*(C+t*H+t^2*A)=L
  second : A=z*(H+2*t*A)+2*z^2*(C+t*H+t^2*A)

theorem collision_of_vanishing {x y a b c d : F}
    (g : Data n L z x y a b (c+t*a) (d+t*b))
    (h : z^3=n) (hx : x+z*a+z^2*(c+t*a)=0) (hy : y+z*b+z^2*(d+t*b)=0) :
    Collision n L (q a b) (dot a b c d) (q c d) t z := by
  obtain ⟨_,h₁,h₂⟩ := g
  subst n
  refine ⟨rfl,?_,?_⟩
  · unfold dot q at h₁ ⊢
    linear_combination h₁-(2*a-b)*hx-(2*b-a)*hy
  · unfold dot q at h₂ ⊢
    linear_combination h₂-(2*(c+t*a)-(d+t*b))*hx-(2*(d+t*b)-(c+t*a))*hy

theorem Collision.equations (h : Collision n L A H C t z)
    (hg : 4*A*C-H^2=3*δ^2) :
    3*z^2*(H+2*t*A)+3*z*A+2*L=0 ∧
    27*A^2*z^2-27*δ^2*n*z-4*L^2=0 ∧ obstruction n L A δ=0 := by
  have p := eliminate
    (show 4*A*(C+t*H+t^2*A)-(H+2*t*A)^2=3*δ^2 by linear_combination hg)
    h.first h.second
  refine ⟨p.1,?_,factor h.root p.2⟩
  rw [←h.root]
  linear_combination p.2

theorem Collision.unique (h : Collision n L A H C t z) (k : Collision n L A H C r z)
    (hg : 4*A*C-H^2=3*δ^2) (hd : δ≠0)
    (hn : n≠0) (h2 : (2:F)≠0) (h3 : (3:F)≠0) : t=r := by
  have hz : z≠0 := by intro he; apply hn;rw [←h.root,he,zero_pow (by decide)]
  by_cases ha : A=0
  · have hh : H≠0 := by
      intro he
      apply mul_ne_zero h3 (pow_ne_zero 2 hd)
      rw [←hg,ha,he]
      ring
    rw [ha] at h k
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hz)) hh)
    linear_combination k.second-h.second
  · apply mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 (pow_ne_zero 2 hz)) h2) ha)
    linear_combination (h.equations hg).1-(k.equations hg).1

private theorem sum_roots (h : Collision n L A H C t z) (k : Collision n L A H C r w)
    (hg : 4*A*C-H^2=3*δ^2) (hw : z≠w) : 27*A^2*(z+w)=27*δ^2*n := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hw)
  linear_combination (h.equations hg).2.1 - (k.equations hg).2.1

/-- Every three distinct shears contain one for which no evaluation
at any cube root of the target can vanish in both coordinates. -/
theorem three_choices {s : F} (hg : 4*A*C-H^2=3*δ^2) (hd : δ≠0)
    (hn : n≠0) (h2 : (2:F)≠0) (h3 : (3:F)≠0)
    (ht : t≠r) (hs : t≠s) (hr : r≠s) :
    (¬∃ z, Collision n L A H C t z) ∨ (¬∃ z, Collision n L A H C r z) ∨
      (¬∃ z, Collision n L A H C s z) := by
  by_contra! all
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,z,hz⟩ := all
  have xy : x≠y := by rintro rfl;exact ht (hx.unique hy hg hd hn h2 h3)
  have xz : x≠z := by rintro rfl;exact hs (hx.unique hz hg hd hn h2 h3)
  have yz : y≠z := by rintro rfl;exact hr (hy.unique hz hg hd hn h2 h3)
  have left := sum_roots hx hy hg xy
  have right := sum_roots hx hz hg xz
  have h27 : (27:F)≠0 := by rw [show (27:F)=3^3 by ring];exact pow_ne_zero 3 h3
  have ha : 27*A^2≠0 := by
    intro he
    apply mul_ne_zero (mul_ne_zero h27 (pow_ne_zero 2 hd)) hn
    rw [←left,he,zero_mul]
  exact yz (add_left_cancel (mul_left_cancel₀ ha (left.trans right.symm)))

#print axioms collision_of_vanishing
#print axioms Collision.equations
#print axioms three_choices

end ThreeCubesResearch.PrimitiveLift
