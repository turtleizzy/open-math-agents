import Dec28SADefect
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Interval

/-! Finiteness for the full tuple of closed integral split rows. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open Filter Topology NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n : ℤ}

theorem k_bounded (hn : 1 < |n|) : ∃ B : ℤ, ∀ w : Point n, w.k ≤ B := by
  by_contra! h
  choose f hf using h
  let l := Filter.map f atTop
  have hk : Tendsto Point.K l atTop := by
    apply tendsto_map'
    apply tendsto_atTop_mono _ (tendsto_intCast_atTop_atTop (R:=ℝ))
    intro i
    change (i:ℝ) ≤ ((f i).k:ℝ)
    exact_mod_cast (hf i).le
  exact (show Escape l 0 from ⟨hn,Or.inl ⟨rfl,hk⟩⟩).impossible

theorem m_bounded (hn : 1 < |n|) (v : Point n) :
    ∃ B : ℤ, ∀ w : Point n, w.k = v.k → |w.m| ≤ B := by
  by_contra! h
  choose f hk hm using h
  let l := Filter.map f atTop
  have ht : Tendsto (fun w => |(w.m:ℝ)|) l atTop := by
    apply tendsto_map'
    apply tendsto_atTop_mono _ (tendsto_intCast_atTop_atTop (R:=ℝ))
    intro i
    change (i:ℝ) ≤ |((f i).m:ℝ)|
    exact_mod_cast (hm i).le
  have he : ∀ᶠ w in l, w.k = v.k := eventually_map.mpr (Eventually.of_forall hk)
  exact (show Escape l v.X from ⟨hn,Or.inr ⟨v,rfl,he,ht⟩⟩).impossible

namespace Point

variable {v w : Point n}

theorem seed_eq (hk : w.k = v.k) : w.C = v.C ∧ w.D = v.D ∧ w.U = v.U := by
  have h := w.seed
  have j := v.seed
  have he : scaleTwo n ≠ 0 := by unfold scaleTwo; split <;> decide
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 he)
    rw [h.chart.c,j.chart.c,hk]
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 he)
    rw [h.chart.d,j.chart.d,hk]
  apply Vec.ext
  · apply mul_left_cancel₀ he
    rw [h.re,j.re,hk]
  · apply mul_left_cancel₀ he
    rw [h.lin,j.lin,hk]
  apply mul_left_cancel₀ he
  rw [h.quad,j.quad]

theorem unique (hk : w.k = v.k) (hm : w.m = v.m) (ht : w.M = v.M) : w = v := by
  obtain ⟨hc,hd,hu⟩ := seed_eq hk
  have hy : w.Y = v.Y := by
    apply mul_left_cancel₀ (mul_ne_zero w.data.dpos.ne' (pow_ne_zero 2 w.data.anonzero))
    rw [← w.row.base,hc,hd,hm]
    exact v.row.base
  have hv : w.V = v.V := by
    have ha : (A n w.C w.D:Eis) ≠ 0 := by exact_mod_cast w.data.anonzero
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [← w.row.pair,hc,hd,hm,hu]
    exact v.row.pair
  have he : w.d = v.d := by rw [w.closed,v.closed,ht,hv]
  cases w
  cases v
  simp only at hk hm ht hc hd hu hy hv he
  subst_vars
  rfl

def cofactor (w : Point n) := N n (G n w.C w.D (A n w.C w.D*w.m))

theorem norm_bound (w : Point n) : w.M.norm ≤ |w.cofactor| := by
  have ne : w.Y^3-n ≠ 0 := by
    intro h
    exact w.frame.unit_three w.row (h.symm ▸ dvd_zero _)
  rw [w.row.eq,map_mul] at ne
  have nz : w.cofactor ≠ 0 := by
    unfold cofactor
    rw [w.row.factor]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 w.data.anonzero)
        (left_ne_zero_of_mul (right_ne_zero_of_mul ne)))
      (mul_ne_zero (pow_ne_zero 3 w.data.dpos.ne') (left_ne_zero_of_mul ne))
  apply Int.le_of_dvd (abs_pos.mpr nz)
  have h : w.M.norm ∣ w.cofactor := by
    unfold cofactor
    rw [w.row.factor]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  simpa using h

theorem coordinate_bound (w : Point n) :
    |w.M.re| ≤ |w.cofactor|+1 ∧ |w.M.im| ≤ |w.cofactor|+1 := by
  have h := w.norm_bound
  rw [norm_formula] at h
  have h₁ := sq_nonneg (w.M.re-w.M.im)
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (w.M.re-1),sq_nonneg (w.M.re+1),sq_nonneg w.M.im]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (w.M.im-1),sq_nonneg (w.M.im+1),sq_nonneg w.M.re]

theorem finite_fiber (v : Point n) : Set.Finite {w : Point n | w.k = v.k ∧ w.m = v.m} := by
  let I := Set.Icc (-(|v.cofactor|+1)) (|v.cofactor|+1)
  have hi : I.Finite := Set.finite_Icc ..
  refine Set.Finite.of_injOn (f:=fun w => (w.M.re,w.M.im)) ?_ ?_ (hi.prod hi)
  · intro w hw
    obtain ⟨hc,hd,_⟩ := seed_eq hw.1
    have he : w.cofactor = v.cofactor := by unfold cofactor; rw [hc,hd,hw.2]
    have b := w.coordinate_bound
    rw [he] at b
    exact ⟨abs_le.mp b.1,abs_le.mp b.2⟩
  intro w hw u hu he
  exact unique (hw.1.trans hu.1.symm) (hw.2.trans hu.2.symm)
    (QuadraticAlgebra.ext (congrArg Prod.fst he) (congrArg Prod.snd he))

end Point

/-- For a fixed n with |n| > 1, all exact closed rows in the split
single-denominator construction form a finite type. The multiplier is unrestricted. -/
theorem finite (hn : 1 < |n|) : Finite (Point n) := by
  apply Set.finite_univ_iff.mp
  apply Set.Finite.of_finite_fibers Point.k
  · obtain ⟨B,hB⟩ := k_bounded hn
    apply (Set.finite_Icc 1 B).subset
    rintro _ ⟨w,_,rfl⟩
    exact ⟨w.k_pos,hB w⟩
  rintro _ ⟨v,_,rfl⟩
  apply Set.Finite.of_finite_fibers Point.m
  · obtain ⟨B,hB⟩ := m_bounded hn v
    apply (Set.finite_Icc (-B) B).subset
    rintro _ ⟨w,hw,rfl⟩
    exact abs_le.mp (hB w hw.2)
  rintro _ ⟨u,hu,rfl⟩
  apply (Point.finite_fiber u).subset
  intro w hw
  have hv : w.k = v.k := hw.1.2
  have h : u.k = v.k := hu.2
  exact ⟨hv.trans h.symm,hw.2⟩

#print axioms k_bounded
#print axioms m_bounded
#print axioms Point.unique
#print axioms Point.finite_fiber
#print axioms finite

end ThreeCubesResearch.CubicBalance.SkewAlgebra
