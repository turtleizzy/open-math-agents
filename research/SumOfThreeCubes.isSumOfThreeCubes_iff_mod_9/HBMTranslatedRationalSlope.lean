import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A real function with rational derivative has a uniform lattice strip
bound away from poles and small slopes. This includes irrational linear
combinations of logarithms in the totally real cubic unit-cone boundary. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedRationalSlope
open Finset Polynomial
open scoped Polynomial Classical

def barrier (P D : ℝ[X]) (c : ℝ) := P^2-C ((c/2)^2)*D^2

private theorem barrier_eval (P D : ℝ[X]) (c x : ℝ) :
    (barrier P D c).eval x=(P.eval x)^2-(c/2)^2*(D.eval x)^2 := by simp [barrier]

private theorem barrier_pos (P D : ℝ[X]) {c x : ℝ} (cp : 0<c) (dn : D.eval x≠0)
    (slope : c≤|P.eval x/D.eval x|) : 0<(barrier P D c).eval x := by
  rw [barrier_eval]
  rw [abs_div] at slope
  have cmp := (le_div_iff₀ (abs_pos.2 dn)).1 slope
  have sq := pow_le_pow_left₀ (mul_nonneg cp.le (abs_nonneg _)) cmp 2
  simp only [mul_pow,sq_abs] at sq
  nlinarith only [sq,mul_pos (sq_pos_of_pos cp) (sq_pos_of_ne_zero dn)]

private theorem interval {F : ℝ→ℝ} (P D : ℝ[X]) {x y c H z : ℝ} (xy : x<y) (cp : 0<c)
    (smooth : ∀ t,D.eval t≠0 → HasDerivAt F (P.eval t/D.eval t) t)
    (free : ∀ t∈Set.Icc x y,(D*barrier P D c).eval t≠0) (sx : c≤|P.eval x/D.eval x|)
    (fx : |F x-z|≤H) (fy : |F y-z|≤H) : (c/2)*(y-x)<2*H := by
  let Q := barrier P D c
  have good (t) (ht : t∈Set.Icc x y) : D.eval t≠0 ∧ Q.eval t≠0 := by
    have e := free t ht;rw [eval_mul,mul_ne_zero_iff] at e;exact e
  have deriv (t) (ht : t∈Set.Icc x y) := smooth t (good t ht).1
  obtain ⟨r,hr,ratio⟩ := exists_hasDerivAt_eq_slope F (fun t => P.eval t/D.eval t) xy
    (fun t ht => (deriv t ht).continuousAt.continuousWithinAt) (fun t ht => deriv t ⟨ht.1.le,ht.2.le⟩)
  have rx : r∈Set.Icc x y := ⟨hr.1.le,hr.2.le⟩
  have xg := good x (Set.left_mem_Icc.2 xy.le)
  have b0 : 0<Q.eval x := barrier_pos P D cp xg.1 sx
  have br : 0<Q.eval r := by
    by_contra! neg
    obtain ⟨t,ht,zero⟩ := intermediate_value_Icc' hr.1.le Q.continuous.continuousOn (show (0:ℝ)∈Set.Icc (Q.eval r) (Q.eval x) from ⟨neg,b0.le⟩)
    exact (good t ⟨ht.1,ht.2.trans hr.2.le⟩).2 zero
  have dn := (good r rx).1
  have slope : c/2 < |P.eval r/D.eval r| := by
    rw [abs_div,lt_div_iff₀ (abs_pos.2 dn)]
    change 0<(barrier P D c).eval r at br
    rw [barrier_eval] at br
    apply (sq_lt_sq₀ (mul_nonneg (by linarith) (abs_nonneg _)) (abs_nonneg _)).1
    simpa [mul_pow,sq_abs] using (sub_pos.1 br)
  rw [ratio,abs_div,abs_of_pos (sub_pos.2 xy),lt_div_iff₀ (sub_pos.2 xy)] at slope
  have triangle := dist_triangle_right (F y) (F x) z
  simp only [Real.dist_eq] at triangle
  linarith

/-- In a one-dimensional strip of half-width H and at points with derivative
at least c in absolute value, the number of integer abscissas is bounded
by m times one plus the degree of an explicit polynomial. -/
theorem lattice (F : ℝ→ℝ) (P D : ℝ[X]) (U : Finset ℤ) {c H : ℝ} (cp : 0<c) (m : ℕ)
    (mp : 0< m) (width : 2*H≤c/2*m) (z : ℝ)
    (smooth : ∀ t,D.eval t≠0 → HasDerivAt F (P.eval t/D.eval t) t)
    (thin : ∀ x∈U,|F x-z|≤H) (safe : ∀ x∈U,D.eval (x:ℝ)≠0 ∧ c≤|P.eval (x:ℝ)/D.eval (x:ℝ)|) :
    U.card≤((D*barrier P D c).natDegree+1)*m := by
  classical
  let G := D*barrier P D c
  let R := G.roots.toFinset
  let : NeZero m := ⟨mp.ne'⟩
  let left (x : ℝ) := R.filter (fun r => r<x)
  let tag (x : U) : Fin (R.card+1)×ZMod m := (⟨(left x.val).card,Nat.lt_succ_of_le (card_le_card (filter_subset ..))⟩,x.val)
  have safeG (x) (hx : x∈U) : G.eval (x:ℝ)≠0 := by
    rw [show G=D*barrier P D c from rfl,eval_mul]
    exact mul_ne_zero (safe x hx).1 (barrier_pos P D cp (safe x hx).1 (safe x hx).2).ne'
  have no (x y : U) (xy : x.val<y.val) (eq : tag x=tag y) : False := by
    have yr := safeG y.val y.property
    have nz : G≠0 := by intro e;rw [e,eval_zero] at yr;exact yr rfl
    have xr : (x.val:ℝ)<y.val := by exact_mod_cast xy
    have ng (t) (ht : t∈Set.Icc (x.val:ℝ) y.val) : G.eval t≠0 := by
      intro zero
      have mem : t∈R := Multiset.mem_toFinset.2 ((mem_roots nz).2 zero)
      have ty : t<(y.val:ℝ) := lt_of_le_of_ne ht.2 (by rintro rfl;exact yr zero)
      have inc : left x.val⊆left y.val := fun r h => mem_filter.2 ⟨(mem_filter.1 h).1,(mem_filter.1 h).2.trans xr⟩
      have strict : left x.val⊂left y.val := (ssubset_iff_of_subset inc).2 ⟨t,mem_filter.2 ⟨mem,ty⟩,fun z => (not_lt_of_ge ht.1) (mem_filter.1 z).2⟩
      exact (card_lt_card strict).ne (congrArg Fin.val (congrArg Prod.fst eq))
    have bound := interval P D xr cp smooth ng (safe x.val x.property).2 (thin x.val x.property) (thin y.val y.property)
    have dv : (m:ℤ)∣y.val-x.val := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
      rw [Int.cast_sub,sub_eq_zero];exact (congrArg Prod.snd eq).symm
    have dist : (m:ℝ)≤(y.val:ℝ)-x.val := by exact_mod_cast Int.le_of_dvd (sub_pos.2 xy) dv
    exact (not_lt_of_ge (width.trans (mul_le_mul_of_nonneg_left dist (by linarith)))) bound
  have inj : Function.Injective tag := by
    intro x y e
    rcases lt_trichotomy x.val y.val with lt|eq|gt
    · exact (no x y lt e).elim
    · exact Subtype.ext eq
    · exact (no y x gt e.symm).elim
  have num : R.card≤G.natDegree := G.roots.toFinset_card_le.trans G.card_roots'
  have cnt := Fintype.card_le_of_injective tag inj
  simp only [Fintype.card_prod,Fintype.card_fin,ZMod.card,Fintype.card_coe] at cnt
  exact cnt.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ num))

#print axioms lattice
end ThreeCubesResearch.HBMTranslatedRationalSlope
