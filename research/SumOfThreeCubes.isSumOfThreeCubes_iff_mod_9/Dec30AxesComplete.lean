import Dec30AxesKernel

/-! Complete a short kernel vector after dividing out its content in relative coordinates. -/
namespace ThreeCubesResearch.Axes

variable {a b B x y u v R : ℤ}

structure BlockBasis (a b B R : ℤ) where
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ
  first : Kernel a b B x y
  second : Kernel a b B u v
  left : |x|≤ R
  right : |y|≤ R
  area : x*v-y*u=B

theorem complete (w : IsCoprime a b) (l : Kernel a b B x y) (n : x≠0 ∨ y≠0)
    (c : |x|≤ R) (e : |y|≤ R) : Nonempty (BlockBasis a b B R) := by
  obtain ⟨s,t,h⟩ := w
  obtain ⟨k,g⟩ := l
  let j := s*x+t*y
  have ax : x=j*a+k*B*t := by unfold j;linear_combination t*g-x*h
  have ay : y=j*b-k*B*s := by unfold j;linear_combination -s*g-y*h
  have nn : j≠0 ∨ k≠0 := by
    by_contra! f
    rw [f.1,f.2] at ax ay
    simp at ax ay
    exact n.elim (fun v => v ax) (fun v => v ay)
  obtain ⟨d,r,m,dn,⟨p,q,u⟩,ri,mi⟩ := primitive nn
  rw [ri,mi] at ax ay
  let z (a' b' : ℤ) := a'*a+b'*B*t
  let y' (a' b' : ℤ) := a'*b-b'*B*s
  have v (a' b' : ℤ) : Kernel a b B (z a' b') (y' a' b') := by
    refine ⟨b',?_⟩
    unfold z y'
    linear_combination B*b'*h
  exact ⟨⟨z r m,y' r m,z q (-p),y' q (-p),v _ _,v _ _,
    bound_by_product dn (by rw [ax] at c;unfold z;convert c using 2;ring),
    bound_by_product dn (by rw [ay] at e;unfold y';convert e using 2;ring),
    by unfold z y';linear_combination B*(p*r+q*m)*h+B*u⟩⟩

theorem generate (h : BlockBasis a b B R) (bp : 0< B) :
    ∃ i j : ℤ, a=i*h.x+j*h.u ∧ b=i*h.y+j*h.v := by
  obtain ⟨j,o⟩ := h.first
  obtain ⟨i,w⟩ := h.second
  refine ⟨-i,j,?_,?_⟩
  · apply mul_left_cancel₀ bp.ne'
    linear_combination h.u*o-h.x*w-a*h.area
  · apply mul_left_cancel₀ bp.ne'
    linear_combination h.v*o-h.y*w-b*h.area

#print axioms complete
#print axioms generate

end ThreeCubesResearch.Axes
