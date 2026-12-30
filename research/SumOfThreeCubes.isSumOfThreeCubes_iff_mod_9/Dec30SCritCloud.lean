import Dec30SCritLayers

/-! The exact linear loss in a bound for both successive-minimum ratios
suffices for counting points in a bounded affine lattice box. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh Finset

variable {X : Finset Vec} {q R G A L M : ℤ} {P u v w : Vec}

theorem Cloud.pick (c : Cloud P q R X) (u : Vec) :
    (∀ x ∈ X, ∀ y ∈ X, cross u (x-y) = 0) ∨
    ∃ v, Tan P q v ∧ sz v ≤ R ∧ cross u v ≠ 0 ∧ MinArea X u v := by
  let Z := (X ×ˢ X).filter (fun x => cross u (x.1-x.2) ≠ 0)
  rcases Z.eq_empty_or_nonempty with h|h
  · left
    intro x hx y hy
    by_contra e
    have t : (x,y) ∈ Z := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,e⟩
    rw [h] at t
    exact notMem_empty _ t
  right
  obtain ⟨⟨x,y⟩,hxy,t⟩ := Z.exists_min_image (fun x => sz (cross u (x.1-x.2))) h
  obtain ⟨k,z⟩ := mem_filter.mp hxy
  obtain ⟨hx,hy⟩ := mem_product.mp k
  have y0 := c.points x hx y hy
  exact ⟨x-y,y0.1,y0.2,z,fun a ha b hb d =>
    t (a,b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,d⟩)⟩

theorem cloud_arithmetic (pq : 0 < q) (pr : 0 < R) (pg : 0 < G) (pa : 0 < A)
    (pl : 0 < L) (r : R^3 ≤ 512*q) (l : L ≤ R) (a : A ≤ 2*L*R)
    (b : R^2 ≤ 128*G*A) (e : M*(q*(A*L)) ≤ (3*A*R+q)*((2*L*R+A)*(R+L))) :
    M ≤ 16384*G := by
  apply le_of_mul_le_mul_right _ (show 0 < q*(A*L) by positivity)
  apply e.trans
  calc
    _ ≤ (3*A*R+q)*((4*L*R)*(2*R)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = 24*A*L*R^3 + 8*q*L*R^2 := by ring
    _ ≤ 24*A*L*(512*q) + 8*q*L*(128*G*A) :=
      add_le_add (mul_le_mul_of_nonneg_left r (by positivity))
        (mul_le_mul_of_nonneg_left b (by positivity))
    _ ≤ _ := by
      have f := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ G by omega)
        (by positivity : 0 ≤ q*(A*L))
      have : 0 < q*A*L := by positivity
      linarith

theorem Cloud.count (c : Cloud P q R X) (hq : 0 < q) (pg : 0 < G)
    (unit : UnitAt P q) (r : R^3 ≤ 512*q) (b : ¬ Large P q G) :
    (#X:ℤ) ≤ 16384*G := by
  obtain ⟨u,f⟩ := (first_both P hq).2
  obtain ⟨ray,tan⟩ := no_large hq pg unit b
  have pl := sz_pos f.ne
  have pr := c.radius
  rcases c.pick u with line|⟨v,d,p,n,z⟩
  · have k : R ≤ 16*G*sz u := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
      linarith [tan _ f.mem f.ne]
    apply le_of_mul_le_mul_right _ pl
    linarith [c.line f line,mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ G by omega) pl.le]
  have nv : v ≠ 0 := fun k => n (by rw [k]; simp [cross])
  have a := (f.shortest v d nv).trans p
  have e := sz_pos n
  have y : R^2 ≤ 128*G*sz (cross u v) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    have t := pow_le_pow_left₀ (by positivity) r 2
    linarith [ray _ (f.mem.cross_mem d unit) n]
  exact cloud_arithmetic hq pr pg e pl r a
    ((cross_sz _ _).trans (mul_le_mul_of_nonneg_left p (by positivity))) y
    (c.space f n z d hq unit)

#print axioms Cloud.pick
#print axioms cloud_arithmetic
#print axioms Cloud.count

end ThreeCubesResearch.SCrit
