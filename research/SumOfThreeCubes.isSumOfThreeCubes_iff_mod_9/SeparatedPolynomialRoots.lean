import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-! For a polynomial with simple complex roots the distance to a nearest
root is bounded by a fixed multiple of the absolute value of the polynomial.
The constant is uniform over the entire real line. -/
noncomputable section
namespace ThreeCubesResearch.SeparatedPolynomialRoots
open Finset Polynomial

private theorem spacing (S : Finset ℂ) (nonempty : S.Nonempty) :
    ∃ e : ℝ, 0<e ∧ ∀ a∈S, ∀ b∈S, a≠b → 2*e≤dist a b := by
  classical
  let gap (z : ℂ × ℂ) : ℝ := if z.1=z.2 then 1 else dist z.1 z.2
  obtain ⟨z,_,least⟩ := (S ×ˢ S).exists_min_image gap (nonempty.product nonempty)
  have pos : 0<gap z := by
    dsimp [gap]
    split_ifs with h
    · norm_num
    · exact dist_pos.mpr h
  refine ⟨gap z/2,by positivity,?_⟩
  intro a ha b hb h
  have le := least (a,b) (mem_product.mpr ⟨ha,hb⟩)
  have actual : gap z≤dist a b := by simpa only [gap,if_neg h] using le
  linarith only [actual]

theorem product_bound (S : Finset ℂ) (nonempty : S.Nonempty) :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℂ, ∃ a∈S, dist t a ≤ C * ∏ b∈S, dist t b := by
  classical
  obtain ⟨e,ep,sep⟩ := spacing S nonempty
  let E := e^(S.card-1)
  have Epos : 0<E := pow_pos ep _
  refine ⟨1/E,by positivity,?_⟩
  intro t
  obtain ⟨a,ha,near⟩ := S.exists_min_image (dist t) nonempty
  refine ⟨a,ha,?_⟩
  have factor (b) (hb : b∈S.erase a) : e≤dist t b := by
    obtain ⟨une,member⟩ := mem_erase.mp hb
    have h := sep a ha b member une.symm
    have tri := dist_triangle a t b
    rw [dist_comm a t] at tri
    linarith only [h,tri,near b member]
  have bd : E≤∏ b∈S.erase a, dist t b := by
    simpa only [prod_const,card_erase_of_mem ha,smul_eq_mul] using
      (prod_le_prod (fun _ _ => ep.le) factor)
  have both := mul_le_mul_of_nonneg_left bd (dist_nonneg (x:=t) (y:=a))
  rw [mul_prod_erase S (dist t) ha] at both
  rw [one_div,←div_eq_inv_mul,le_div_iff₀ Epos]
  exact both

theorem close_real (f : ℂ[X]) (sep : f.Separable) (degree : 0<f.natDegree) :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, ∃ a ∈ f.roots.toFinset, |t-a.re| ≤ C*‖f.eval (t:ℂ)‖ := by
  classical
  have nd := nodup_roots sep
  have split := IsAlgClosed.splits f
  have rn : f.roots≠0 := by
    intro z
    have count := split.natDegree_eq_card_roots
    rw [z,Multiset.card_zero] at count
    omega
  have sn : f.roots.toFinset.Nonempty := by
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero rn
    exact ⟨a,Multiset.mem_toFinset.mpr ha⟩
  have ln : 0<‖f.leadingCoeff‖ := norm_pos_iff.mpr
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt degree))
  obtain ⟨K,kp,spec⟩ := product_bound f.roots.toFinset sn
  refine ⟨K/‖f.leadingCoeff‖,div_pos kp ln,?_⟩
  intro t
  obtain ⟨a,ha,bd⟩ := spec (t:ℂ)
  have vals : f.roots.toFinset.val=f.roots := by
    rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd]
  have prodform : (f.roots.map ((t:ℂ)-·)).prod = ∏ b∈f.roots.toFinset, ((t:ℂ)-b) := by
    change _=(f.roots.toFinset.val.map _).prod
    rw [vals]
  have ev : ‖f.eval (t:ℂ)‖=‖f.leadingCoeff‖*∏ b∈f.roots.toFinset, dist (t:ℂ) b := by
    rw [split.eval_eq_prod_roots,prodform,norm_mul,norm_prod]
    simp only [dist_eq_norm]
  refine ⟨a,ha,?_⟩
  have realbd : |t-a.re|≤dist (t:ℂ) a := by
    simpa only [Complex.sub_re,Complex.ofReal_re,dist_eq_norm] using Complex.abs_re_le_norm ((t:ℂ)-a)
  rw [ev,←mul_assoc,div_mul_cancel₀ _ ln.ne']
  exact realbd.trans bd

#print axioms close_real
end ThreeCubesResearch.SeparatedPolynomialRoots
