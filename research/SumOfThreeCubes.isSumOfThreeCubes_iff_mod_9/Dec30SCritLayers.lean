import Dec30SCritFibers

/-! Successive counts in a line, its containing plane and the ambient
space. The determinant and area spacings retain their full size. -/
namespace ThreeCubesResearch.SCrit

open Stride FX.Mesh Finset
variable {X Y : Finset Vec} {q R : ℤ} {P u v w : Vec}

structure Cloud (P : Vec) (q R : ℤ) (X : Finset Vec) : Prop where
  radius : 0 < R
  points : ∀ x ∈ X, ∀ y ∈ X, Tan P q (x-y) ∧ sz (x-y) ≤ R

theorem Cloud.sub (c : Cloud P q R X) (s : Y ⊆ X) : Cloud P q R Y :=
  ⟨c.radius,fun x hx y hy => c.points x (s hx) y (s hy)⟩

theorem Cloud.line (c : Cloud P q R X) (f : First (Tan P q) u)
    (par : ∀ x ∈ X, ∀ y ∈ X, cross u (x-y) = 0) :
    (#X:ℤ) * sz u ≤ R+sz u := by
  obtain ⟨i,hi⟩ := max_coord u
  have key (x) (hx : x ∈ X) (y) (hy : y ∈ X) :
      |x i - y i| = sz (x-y) := along_line f.ne hi (par x hx y hy)
  have k : Set.InjOn (fun x : Vec => x i) X := by
    intro x hx y hy e
    by_contra n
    have t := key x hx y hy
    change x i=y i at e
    rw [e,sub_self,abs_zero] at t
    exact (sz_pos (sub_ne_zero.mpr n)).ne t
  rw [← card_image_of_injOn k]
  apply separated (sz_pos f.ne) c.radius.le
  · intro x hx y hy
    rw [key x hx y hy]
    exact (c.points x hx y hy).2
  · intro x hx y hy ne
    rw [key x hx y hy]
    exact f.shortest _ (c.points x hx y hy).1
      (sub_ne_zero.mpr (fun h => ne (congrFun h i)))

theorem plane_par (e : det u v w = 0) :
    cross (cross u v) (cross u w) = 0 := by
  rw [show cross (cross u v) (cross u w) = (det u v w) • u by
    ext i; fin_cases i <;> simp [det,dot,cross] <;> ring,e,zero_smul]

def MinArea (X : Finset Vec) (u v : Vec) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, cross u (x-y) ≠ 0 → sz (cross u v) ≤ sz (cross u (x-y))

theorem Cloud.plane (c : Cloud P q R X) (f : First (Tan P q) u)
    (off : cross u v ≠ 0) (area : MinArea X u v)
    (par : ∀ x ∈ X, ∀ y ∈ X, det u v (x-y)=0) :
    (#X:ℤ) * (sz (cross u v)*sz u) ≤ (2*sz u*R+sz (cross u v))*(R+sz u) := by
  obtain ⟨i,hi⟩ := max_coord (cross u v)
  let F := fun x => cross u x i
  have key (x) (hx : x ∈ X) (y) (hy : y ∈ X) :
      |F x-F y| = sz (cross u (x-y)) := by
    rw [show F x-F y = cross u (x-y) i by
      unfold F; fin_cases i <;> simp [cross] <;> ring]
    exact along_line off hi (plane_par (par x hx y hy))
  have z := sz_pos f.ne
  have t := c.radius
  apply fibers (f:=F) (sz_pos off) (by positivity) (by positivity)
  · intro x hx y hy
    rw [key x hx y hy]
    exact (cross_sz _ _).trans (mul_le_mul_of_nonneg_left (c.points x hx y hy).2
      (by positivity))
  · intro x hx y hy ne
    rw [key x hx y hy]
    apply area x hx y hy
    intro e
    have y' := key x hx y hy
    rw [e,show sz 0 = 0 by simp [sz]] at y'
    exact ne (sub_eq_zero.mp (abs_eq_zero.mp y'))
  intro a
  apply (c.sub (filter_subset _ _)).line f
  intro x hx y hy
  obtain ⟨j,b⟩ := mem_filter.mp hx
  obtain ⟨k,d⟩ := mem_filter.mp hy
  have t := key x j y k
  rw [b,d,sub_self,abs_zero] at t
  by_contra ne
  exact (sz_pos ne).ne t

theorem det_sub (u v x y : Vec) :
    det u v x - det u v y = det u v (x-y) := by
  simp [det,dot]; ring

theorem det_dot_size (u v w : Vec) :
    |det u v w| ≤ 3*sz (cross u v)*sz w := by
  unfold det dot
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (pair _ _ _ _)).trans
  exact (add_le_add (add_le_add (pair _ _ _ _) (pair _ _ _ _)) le_rfl).trans_eq (by ring)

theorem det_tan (hu : Tan P q u) (hv : Tan P q v) (hw : Tan P q w) (unit : UnitAt P q) :
    q ∣ det u v w := by
  obtain ⟨a,x,e⟩ := hu.cross_mem hv unit
  rw [det,e,show dot (a • P + q • x) w = a * dot w P + q * dot x w by simp [dot];ring]
  exact dvd_add (dvd_mul_of_dvd_right hw a) (dvd_mul_right _ _)

theorem Cloud.space (c : Cloud P q R X) (f : First (Tan P q) u)
    (off : cross u v ≠ 0) (area : MinArea X u v) (hv : Tan P q v)
    (hq : 0 < q) (unit : UnitAt P q) :
    (#X:ℤ) * (q * (sz (cross u v)*sz u)) ≤
    (3*sz (cross u v)*R+q)*((2*sz u*R+sz (cross u v))*(R+sz u)) := by
  have z := sz_pos f.ne
  have t := c.radius
  have h := sz_pos off
  apply fibers (f:=det u v) hq (by positivity) (by positivity)
  · intro x hx y hy
    rw [det_sub]
    exact (det_dot_size _ _ _).trans (mul_le_mul_of_nonneg_left (c.points x hx y hy).2
      (by positivity))
  · intro x hx y hy ne
    rw [det_sub]
    have e := det_tan f.mem hv (c.points x hx y hy).1 unit
    have d : det u v (x-y) ≠ 0 := by rw [← det_sub]; exact sub_ne_zero.mpr ne
    exact Int.le_of_dvd (abs_pos.mpr d) (by rw [← Int.natCast_natAbs, Int.dvd_natAbs]; exact e)
  intro a
  apply (c.sub (filter_subset _ _)).plane f off
  · exact fun x hx y hy => area x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  intro x hx y hy
  rw [← det_sub,(mem_filter.mp hx).2,(mem_filter.mp hy).2,sub_self]

#print axioms Cloud.line
#print axioms Cloud.plane
#print axioms Cloud.space

end ThreeCubesResearch.SCrit
