import Dec26CyclicSplit

/-! The two cyclic leading directions and the split leading direction. -/
namespace ThreeCubesResearch.CyclicField
open Polynomial CyclicNorm

def Represented (x : ℚ) : Prop := ∃ a b : ℚ, x=form a b

def Section (f : ℚ[X]) : Prop := ∃ a b d : ℚ[X], d≠0 ∧ f*d^3=form a b

theorem eval_form {f d a b : ℚ[X]} {t : ℚ} (hd : d.eval t ≠ 0)
    (h : f*d^3=form a b) : Represented (f.eval t) := by
  refine ⟨a.eval t/d.eval t,b.eval t/d.eval t,?_⟩
  unfold form at h ⊢
  have he := congrArg (eval t) h
  simp only [eval_mul,eval_sub,eval_pow,eval_ofNat] at he
  field_simp
  linear_combination he

theorem first_case {a b u v d f : ℚ[X]} {t : ℚ} {c : ℚ[X]}
    (hd : d.eval t ≠ 0) (e : a^3+b^3=f*d^3)
    (h : join a b=liftQ c*(join u v)^3) : Section f := by
  rw [join_cube,join_mul_left] at h
  obtain ⟨ha,hb⟩ := join_injective h
  rw [ha,hb] at e
  exact ⟨_,_,d,by intro hz; simp [hz] at hd,e.symm.trans (first_rotation u v c)⟩

theorem second_case {a b u v d f : ℚ[X]} {t : ℚ} {c : ℚ[X]}
    (hd : d.eval t ≠ 0) (e : a^3+b^3=f*d^3)
    (h : join a b=liftQ c*W*(join u v)^3) : Section f := by
  rw [join_cube,mul_assoc,W_mul_join,join_mul_left] at h
  obtain ⟨ha,hb⟩ := join_injective h
  rw [ha,hb, mul_neg, ← neg_mul] at e
  exact ⟨_,_,d,by intro hz; simp [hz] at hd,e.symm.trans (second_rotation u v c)⟩

theorem third_case {a b u v d f : ℚ[X]} {t c q : ℚ}
    (pf : Prime f) (lf : f.leadingCoeff=q^3) (hd : d.eval t ≠ 0) (nc : c≠0)
    (ab : IsCoprime a b) (fd : f ∣ a+b) (e : a^3+b^3=f*d^3)
    (h : join a b=liftQ (C c)*(1-W)*(join u v)^3) :
    Small f t (max u.natDegree v.natDegree) := by
  rw [join_cube,mul_assoc,diff_mul_join,join_mul_left] at h
  obtain ⟨ha,hb⟩ := join_injective h
  have cop : IsCoprime u v := by
    obtain ⟨m,n,mn⟩ := ab
    rw [ha,hb] at mn
    unfold re3 im3 at mn
    refine ⟨C c*((m-n)*(u^2-3*v^2)),C c*((m-n)*v^2+(m+2*n)*(3*u^2-3*u*v)),?_⟩
    linear_combination mn
  have dd : f ∣ u*(-v)*(v-u) := by
    have sum : a+b=C (9*c)*(u*(-v)*(v-u)) := by
      rw [ha,hb,map_mul,map_ofNat]
      unfold re3 im3
      ring
    rw [sum] at fd
    exact (pf.dvd_mul.mp fd).resolve_left fun hv =>
      pf.not_isUnit (isUnit_of_dvd_unit hv (isUnit_C.mpr (mul_ne_zero (by norm_num) nc).isUnit))
  apply split_three (x:=u) (y:= -v) (z:=v-u) (g:=3*C c*(u^2-u*v+v^2))
    pf lf hd cop.neg_right (by ring) _ dd (le_max_left _ _) _ (natDegree_sub_le _ _ |>.trans (max_comm _ _).le)
  · rw [←e,ha,hb]
    unfold re3 im3
    ring
  · rw [natDegree_neg]; exact le_max_right _ _

theorem lift_C (q : ℚ) : C (base q) = liftQ (C q) := (Polynomial.map_C base).symm

theorem join_nonzero {a b : ℚ[X]} {f : ℚ[X]} (pf : Prime f)
    (ab : IsCoprime a b) : join a b ≠ 0 := by
  intro h
  have div : liftQ f ∣ join a b := by rw [h]; exact dvd_zero _
  obtain ⟨fa,fb⟩ := dvd_join div
  exact pf.not_isUnit (ab.isUnit_of_dvd' fa fb)

theorem height_drop {a b u v : ℚ[X]} (ne : join a b ≠ 0)
    (e : join a b = C (join a b).leadingCoeff*(join u v)^3)
    (pos : 0 < max a.natDegree b.natDegree) :
    max u.natDegree v.natDegree < max a.natDegree b.natDegree := by
  have dc := congrArg Polynomial.natDegree e
  rw [natDegree_C_mul_of_isUnit (leadingCoeff_ne_zero.mpr ne).isUnit,natDegree_pow,
    join_degree,join_degree] at dc
  omega

end ThreeCubesResearch.CyclicField
