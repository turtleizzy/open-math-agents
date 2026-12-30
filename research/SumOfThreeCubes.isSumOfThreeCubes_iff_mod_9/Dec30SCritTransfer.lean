import Dec30SCritLattice

/-! A small first minimum forces a large gap on one of the two sides.
The proof uses integer cross products. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh

variable {P x u v w : Vec} {g D q a : ℤ}

/-- A local line is primitive at the modulus. -/
def UnitAt (P : Vec) (q : ℤ) : Prop := ∃ R, q ∣ dot R P - 1

/-- At least one of the successive-minimum ratios is large. -/
def Large (P : Vec) (q g : ℤ) : Prop :=
  (∃ u, Gap (Ray P q) u g) ∨ (∃ v, Gap (Tan P q) v g)

theorem first_of {L : Vec → Prop} (h : L u) (n : u ≠ 0) : ∃ w, First L w := by
  classical
  have ex : ∃ a : ℕ, ∃ v, L v ∧ v ≠ 0 ∧ sz v = (a:ℤ) :=
    ⟨(sz u).natAbs,u,h,n,(Int.natAbs_of_nonneg (sz_nonneg _)).symm⟩
  obtain ⟨v,k,e,s⟩ := Nat.find_spec ex
  refine ⟨v,k,e,?_⟩
  intro x l f
  have a := Nat.find_min' ex
    (show ∃ y, L y ∧ y ≠ 0 ∧ sz y = ((sz x).natAbs:ℤ) from
       ⟨x,l,f,(Int.natAbs_of_nonneg (sz_nonneg _)).symm⟩)
  rw [s,← Int.natAbs_of_nonneg (sz_nonneg x)]
  exact_mod_cast a

theorem first_both (P : Vec) (hq : 0 < q) :
    (∃ u, First (Ray P q) u) ∧ (∃ v, First (Tan P q) v) := by
  let e : Vec := ![1,0,0]
  have n : q • e ≠ 0 := fun t => hq.ne' (by simpa [e] using congrFun t 0)
  exact ⟨first_of ⟨0,e,by simp⟩ n,first_of (show Tan P q (q • e) by
    unfold Tan; rw [dot_sc]; exact dvd_mul_right _ _) n⟩

theorem Ray.cross_mem (h : Ray P q u) (k : Ray P q v) :
    ∃ w, Tan P q w ∧ cross u v = q • w := by
  obtain ⟨a,x,rfl⟩ := h
  obtain ⟨b,y,rfl⟩ := k
  refine ⟨a • cross P y + b • cross x P + q • cross x y,?_,?_⟩
  · exact ⟨det x y P,by simp [det,dot,cross]; ring⟩
  · ext i; fin_cases i <;> simp [cross] <;> ring

theorem Tan.cross_mem (h : Tan P q u) (k : Tan P q v) (unit : UnitAt P q) :
    Ray P q (cross u v) := by
  obtain ⟨a,f⟩ := h
  obtain ⟨b,m⟩ := k
  obtain ⟨R,c,l⟩ := unit
  have e : (dot u P) • cross v R + (dot v P) • cross R u + (dot R P) • cross u v =
      (det u v R) • P := by
    ext i; fin_cases i <;> simp [det,dot,cross] <;> ring
  rw [f,m,sub_eq_iff_eq_add.mp l] at e
  refine ⟨det u v R,-(a • cross v R + b • cross R u + c • cross u v),?_⟩
  rw [← e]
  ext i; simp; ring

theorem First.alternative {L : Vec → Prop} (f : First L x) (g : ℤ) :
    Gap L x g ∨ ∃ w, L w ∧ cross x w ≠ 0 ∧ sz w < g * sz x := by
  by_cases h : Gap L x g
  · exact Or.inl h
  right
  by_contra! t
  exact h ⟨f,t⟩

theorem no_large_bounds (hq : 0 < q) (f : First (Ray P q) u) (w : First (Tan P q) v)
    (unit : UnitAt P q) (e : ¬ Large P q g) :
    q * sz v < 2*g*sz u^2 ∧ sz u < 2*g*sz v^2 := by
  obtain h|⟨x,m,z,d⟩ := f.alternative g
  · exact (e (.inl ⟨u,h⟩)).elim
  obtain k|⟨y,l,t,r⟩ := w.alternative g
  · exact (e (.inr ⟨v,k⟩)).elim
  obtain ⟨W,hw,eq⟩ := f.mem.cross_mem m
  have nz : W ≠ 0 := fun a => z (by rw [a,smul_zero] at eq; exact eq)
  constructor
  · calc
      q * sz v ≤ q * sz W := mul_le_mul_of_nonneg_left (w.shortest _ hw nz) hq.le
      _ = sz (cross u x) := by rw [eq,sc_sz,abs_of_pos hq]
      _ ≤ 2*sz u*sz x := cross_sz _ _
      _ < 2*sz u*(g*sz u) := mul_lt_mul_of_pos_left d (by have := sz_pos f.ne; positivity)
      _ = _ := by ring
  · calc
      sz u ≤ sz (cross v y) := f.shortest _ (w.mem.cross_mem l unit) t
      _ ≤ 2*sz v*sz y := cross_sz _ _
      _ < 2*sz v*(g*sz v) := mul_lt_mul_of_pos_left r (by have := sz_pos w.ne; positivity)
      _ = _ := by ring

theorem no_large (hq : 0 < q) (hg : 0 < g) (unit : UnitAt P q)
    (e : ¬ Large P q g) :
    (∀ x, Ray P q x → x ≠ 0 → q^2 < 8*g^3*sz x^3) ∧
    (∀ x, Tan P q x → x ≠ 0 → q < 8*g^3*sz x^3) := by
  obtain ⟨⟨u,f⟩,⟨v,w⟩⟩ := first_both P hq
  obtain ⟨a,b⟩ := no_large_bounds hq f w unit e
  have pu := sz_pos f.ne
  have pv := sz_pos w.ne
  constructor
  · intro x hx n
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ pu.le (f.shortest _ hx n) 3) (by positivity : 0 ≤ 8*g^3))
    apply lt_of_mul_lt_mul_right _ pu.le
    calc
      q^2 * sz u < q^2 * (2*g*sz v^2) := mul_lt_mul_of_pos_left b (by positivity)
      _ = 2*g*(q*sz v)^2 := by ring
      _ ≤ 2*g*(2*g*sz u^2)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) a.le 2) (by positivity)
      _ = _ := by ring
  · intro x hx n
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ pv.le (w.shortest _ hx n) 3) (by positivity : 0 ≤ 8*g^3))
    apply lt_of_mul_lt_mul_right _ pv.le
    calc
      q*sz v < 2*g*sz u^2 := a
      _ ≤ 2*g*(2*g*sz v^2)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ pu.le b.le 2) (by positivity)
      _ = _ := by ring

#print axioms first_both
#print axioms Ray.cross_mem
#print axioms Tan.cross_mem
#print axioms no_large_bounds
#print axioms no_large

end ThreeCubesResearch.SCrit
