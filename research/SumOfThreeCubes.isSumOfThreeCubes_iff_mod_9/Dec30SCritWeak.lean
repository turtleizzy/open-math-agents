import Dec30SCritPigeon

/-! Either kind of weak shortening forces a large gap. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh

variable {P x u v : Vec} {q D g : ℤ}

theorem UnitAt.down (f : UnitAt P q) (d : D ∣ q) : UnitAt P D := by
  obtain ⟨R,h⟩ := f
  exact ⟨R,d.trans h⟩

theorem Ray.cancel (pd : D ≠ 0) (unit : UnitAt P D)
    (h : Ray P (q*D) (D • x)) : Ray P q x := by
  obtain ⟨a,w,e⟩ := h
  have d := unit.cancel (a:=a) (fun i => by
    have t := congrFun e i
    exact ⟨x i-q*w i,by simp at t; linear_combination -t⟩)
  obtain ⟨c,rfl⟩ := d
  refine ⟨c,w,?_⟩
  ext i
  apply mul_left_cancel₀ pd
  have t := congrFun e i
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply] at t ⊢
  linear_combination t

theorem ray_weak (hq : 0 < q) (pd : 0 < D) (hg : 0 < g) (big : 64*g^3 ≤ D)
    (unit : UnitAt P (q*D)) (f : First (Ray P (q*D)) (D • u)) :
    Large P q g := by
  by_contra bad
  have nz : u ≠ 0 := fun z => f.ne (by rw [z,smul_zero])
  have h := f.mem.cancel pd.ne' (unit.down (dvd_mul_left _ _))
  have t := (no_large hq hg (unit.down (dvd_mul_right _ _)) bad).1 _ h nz
  have l := f.ray_upper (mul_pos hq pd) unit
  rw [sc_sz,abs_of_pos pd,mul_pow,mul_pow] at l
  have a : D * sz u ^ 3 ≤ 8*q^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < D^2 by positivity)
    linear_combination l
  have c := mul_le_mul_of_nonneg_right big (pow_nonneg (sz_nonneg u) 3)
  linarith

theorem tan_weak (hq : 0 < q) (pd : 0 < D) (hg : 0 < g) (big : 64*g^3 ≤ D)
    (unit : UnitAt P (q*D)) (f : First (Tan P q) u) (h : Tan P (q*D) u) :
    Large P (q*D) g := by
  by_contra bad
  have t := (no_large (mul_pos hq pd) hg unit bad).2 _ h f.ne
  have l := f.tan_upper hq
  have a := mul_le_mul_of_nonneg_left l (show 0 ≤ 8*g^3 by positivity)
  have c := mul_le_mul_of_nonneg_left big hq.le
  linarith

#print axioms Ray.cancel
#print axioms ray_weak
#print axioms tan_weak

end ThreeCubesResearch.SCrit
