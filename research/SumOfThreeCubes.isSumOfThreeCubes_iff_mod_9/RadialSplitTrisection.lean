import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

/-! Independent marks in an ordered cubic cover and a rational mesh for
the real approximation on its elliptic parameter curve. -/
namespace ThreeCubesResearch.RadialSplitTrisection

theorem independent_marks {G : Type*} [AddCommGroup G] (p q r : G)
    (s t : G →+ G) (sp : s p = q) (sq : s q = p) (sr : s r = r)
    (tp : t p = p) (tq : t q = r) (tr : t r = q)
    (traceOrder : ∀ k : ℤ, k • (p+q+r) = 0 → k = 0)
    (differenceOrder : ∀ k : ℤ, k • ((p-q)+(p-r)) = 0 → k = 0)
    {a b c : ℤ} (rel : a • p + b • q + c • r = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have pq (k : ℤ) (h : k • (p-q) = 0) : k = 0 := by
    have h' : k • (p-r) = 0 := by
      simpa only [map_zsmul, map_sub, tp, tq, map_zero] using congrArg t h
    apply differenceOrder
    rw [zsmul_add, h, h', add_zero]
  have qr (k : ℤ) (h : k • (q-r) = 0) : k = 0 := by
    have h' : k • (p-r) = 0 := by
      simpa only [map_zsmul, map_sub, sq, sr, map_zero] using congrArg s h
    apply pq k
    simpa only [map_zsmul, map_sub, tp, tr, map_zero] using congrArg t h'
  have hs : a • q + b • p + c • r = 0 := by
    simpa only [map_add, map_zsmul, sp, sq, sr, map_zero] using congrArg s rel
  have ht : a • p + b • r + c • q = 0 := by
    simpa only [map_add, map_zsmul, tp, tq, tr, map_zero] using congrArg t rel
  have eq₁ : a-b = 0 := by
    apply pq
    calc
      (a-b) • (p-q) = (a • p + b • q + c • r) - (a • q + b • p + c • r) := by
        simp only [sub_zsmul, zsmul_sub]
        abel
      _ = 0 := by rw [rel, hs, sub_self]
  have eq₂ : b-c = 0 := by
    apply qr
    calc
      (b-c) • (q-r) = (a • p + b • q + c • r) - (a • p + b • r + c • q) := by
        simp only [sub_zsmul, zsmul_sub]
        abel
      _ = 0 := by rw [rel, ht, sub_self]
  have ab := sub_eq_zero.mp eq₁
  have bc := sub_eq_zero.mp eq₂
  subst b
  subst c
  have z := traceOrder a (by simpa only [zsmul_add] using rel)
  exact ⟨z,z,z⟩

theorem mesh_residue {p q : ℤ} (hq : 0 < q) (h : IsCoprime p q) (k : ℤ) :
    ∃ j m : ℤ, 0 ≤ j ∧ j < q ∧ j*p - k = q*m := by
  obtain ⟨a,b,bez⟩ := h
  refine ⟨(a*k)%q, -(b*k+p*((a*k)/q)), Int.emod_nonneg _ (ne_of_gt hq),
    Int.emod_lt_of_pos _ hq, ?_⟩
  linear_combination p*(Int.emod_add_mul_ediv (a*k) q) + k*bez

theorem rotation_mesh {p q : ℤ} {α u : ℝ} (hq : 0 < q) (cop : IsCoprime p q)
    (approximation : |(q:ℝ)*α-p| ≤ 1/(q:ℝ)) :
    ∃ j m : ℤ, 0 ≤ j ∧ j < q ∧ |(j:ℝ)*α-u-m| * q ≤ 3/2 := by
  let k : ℤ := round ((q:ℝ)*u)
  obtain ⟨j,m,j0,jq,rel⟩ := mesh_residue hq cop k
  refine ⟨j,m,j0,jq,?_⟩
  have relR : (j:ℝ)*p-k = (q:ℝ)*m := by exact_mod_cast rel
  have qpos : (0:ℝ) < q := by exact_mod_cast hq
  have jpos : (0:ℝ) ≤ j := by exact_mod_cast j0
  have jqR : (j:ℝ) ≤ q := by exact_mod_cast jq.le
  have near : |(k:ℝ)-(q:ℝ)*u| ≤ 1/2 := by
    rw [abs_sub_comm]
    exact abs_sub_round _
  have err : |(j:ℝ)*((q:ℝ)*α-p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg jpos]
    calc
      (j:ℝ) * |(q:ℝ)*α-p| ≤ (q:ℝ) * (1/(q:ℝ)) :=
        mul_le_mul jqR approximation (abs_nonneg _) qpos.le
      _ = 1 := by field_simp
  have expand : ((j:ℝ)*α-u-m)*q = (j:ℝ)*((q:ℝ)*α-p)+((k:ℝ)-(q:ℝ)*u) := by
    linear_combination relR
  calc
    |(j:ℝ)*α-u-m| * q = |((j:ℝ)*α-u-m)*q| := by rw [abs_mul, abs_of_pos qpos]
    _ ≤ |(j:ℝ)*((q:ℝ)*α-p)| + |(k:ℝ)-(q:ℝ)*u| := expand ▸ abs_add_le _ _
    _ ≤ 3/2 := by linarith

#print axioms independent_marks
#print axioms rotation_mesh
end ThreeCubesResearch.RadialSplitTrisection
