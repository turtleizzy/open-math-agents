import Dec30IXSpanLift

/-! Dividing the endpoint relation by its primitive linear factor, over the integers. -/
namespace ThreeCubesResearch.IX.Span

theorem L.ext' {r s : L} (h : r.x = s.x) (k : r.y = s.y) : r = s := by
  cases r
  cases s
  simp_all

theorem Q.ext' {r s : Q} (h : r.x = s.x) (k : r.y = s.y) (l : r.z = s.z) : r = s := by
  cases r
  cases s
  simp_all

def L.minus (r s : L) : L := ⟨r.x-s.x,r.y-s.y⟩
def Q.minus (r s : Q) : Q := ⟨r.x-s.x,r.y-s.y,r.z-s.z⟩

theorem L.at_zero {e f g : L} (h : f.det g = 1)
    (he : e.val (-f.y) f.x = 0) : ∃ t : ℤ, L.scale t f = e := by
  refine ⟨e.val g.y (-g.x), L.ext' ?_ ?_⟩
  · simp only [L.val,L.scale]
    simp only [L.det,L.val] at h he
    linear_combination e.x*h-g.x*he
  · simp only [L.val,L.scale]
    simp only [L.det,L.val] at h he
    linear_combination e.y*h-g.y*he

def Q.split (c : Q) (f g : L) : L :=
  let a := c.val g.y (-g.x)
  let b := -2*c.x*g.y*f.y+c.y*(g.y*f.x+g.x*f.y)-2*c.z*g.x*f.x
  ⟨a*f.x+b*g.x, a*f.y+b*g.y⟩

theorem Q.at_zero {c : Q} {f g : L} (h : f.det g = 1)
    (hc : c.val (-f.y) f.x = 0) : ∃ e, f.op e = c := by
  have h2 : f.det g ^ 2 = 1 := by rw [h, one_pow]
  refine ⟨c.split f g, Q.ext' ?_ ?_ ?_⟩
  · simp only [L.op,Q.split,Q.val]
    simp only [L.det,Q.val] at h2 hc
    linear_combination c.x*h2 - g.x^2*hc
  · simp only [L.op,Q.split,Q.val]
    simp only [L.det,Q.val] at h2 hc
    linear_combination c.y*h2 - 2*g.x*g.y*hc
  · simp only [L.op,Q.split,Q.val]
    simp only [L.det,Q.val] at h2 hc
    linear_combination c.z*h2 - g.y^2*hc

theorem col_inj {f g : L} (h : f.det g = 1) {a b : Q} (he : col f a = col f b) :
    a = b := by
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  have h3 := congrFun he 3
  simp [col] at h0 h1 h2 h3
  by_cases hx : f.x = 0
  · have hy : f.y ≠ 0 := fun hy => by simp [L.det,hx,hy] at h
    simp [hx] at h1 h2
    exact Q.ext' (h1.resolve_right hy) (h2.resolve_right hy) (h3.resolve_right hy)
  · have hx0 := h0.resolve_right hx
    rw [hx0] at h1
    have hx1 := mul_left_cancel₀ hx (add_right_cancel h1)
    rw [hx1] at h2
    exact Q.ext' hx0 hx1 (mul_left_cancel₀ hx (add_right_cancel h2))

#print axioms L.at_zero
#print axioms Q.at_zero
#print axioms col_inj

/-- The common scalar r can be any integer clearing the ratio of the
two endpoint vectors. -/
def Edge (a : Q) (d : L) (j : Q) (f : L) (r : ℤ) : Prop :=
  ∃ (e : L) (c : Q) (s : ℤ), col f j = col e a - col d c ∧
    r*e.val (-f.y) f.x = s*d.val (-f.y) f.x ∧
    r*c.val (-f.y) f.x = s*a.val (-f.y) f.x

theorem edge_plane {a j : Q} {d f g : L} {r : ℤ} (h : f.det g = 1)
    (he : Edge a d j f r) :
    InSpan a d (col f j) ∧ ∃ p, restrict a d p = Q.scale r j := by
  obtain ⟨e,c,s,hj,hl,hq⟩ := he
  constructor
  · refine ⟨e,Q.scale (-1) c,?_⟩
    rw [hj]
    funext i
    fin_cases i <;> simp [col,Q.scale] <;> ring
  have h1 : ((L.scale r e).minus (L.scale s d)).val (-f.y) f.x = 0 := by
    simp only [L.val,L.minus,L.scale] at hl ⊢
    linear_combination hl
  have h2 : ((Q.scale r c).minus (Q.scale s a)).val (-f.y) f.x = 0 := by
    simp only [Q.val,Q.minus,Q.scale] at hq ⊢
    linear_combination hq
  obtain ⟨t,ht⟩ := L.at_zero h h1
  obtain ⟨u,hu⟩ := Q.at_zero h h2
  refine ⟨⟨u.x,u.y,t⟩,col_inj h ?_⟩
  have pol : col f (restrict a d ⟨u.x,u.y,t⟩) =
      col (L.scale t f) a - col d (f.op u) := by
    funext i
    fin_cases i <;> simp [col,restrict,L.scale,L.op] <;> ring
  have rhs : col f (Q.scale r j) = r • col f j := by
    funext i
    fin_cases i <;> simp [col,Q.scale] <;> ring
  rw [pol,ht,hu,rhs,hj]
  funext i
  fin_cases i <;> simp [col,L.minus,L.scale,Q.minus,Q.scale] <;> ring

theorem edge_resultant {a j k : Q} {d f g u v : L} {r s : ℤ}
    (hd : d.y ≠ 0) (hfg : f.det g = 1) (huv : u.det v = 1)
    (hj : Edge a d j f r) (hk : Edge a d k u s) :
    res21 a d ∣ r*s*res22 j k ∧
    ∃ p q, restrict a d p = Q.scale r j ∧ restrict a d q = Q.scale s k ∧
      r^2*s^2*res22 j k = res21 a d * graph a d (meet p q) := by
  obtain ⟨hf,p,hp⟩ := edge_plane hfg hj
  obtain ⟨hu,q,hq⟩ := edge_plane huv hk
  exact ⟨two_cuts hd hfg huv hf hu hp hq,p,q,hp,hq,scaled_restrictions hp hq⟩

#print axioms edge_plane
#print axioms edge_resultant

end ThreeCubesResearch.IX.Span
