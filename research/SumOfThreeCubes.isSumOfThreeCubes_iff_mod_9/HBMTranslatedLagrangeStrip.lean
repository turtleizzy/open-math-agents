import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A lattice strip with a lower derivative bound contains uniformly few
separated abscissae. A barycentric interpolation identity replaces a
continuous subdivision into regions with derivatives of constant sign. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedLagrangeStrip
open Finset Polynomial Lagrange
open scoped Polynomial Classical

/-- The off-diagonal differentiation matrix of the Lagrange interpolation
basis. Multiplying by the two denominators makes the identity exact. -/
theorem off_diagonal {ι : Type*} [DecidableEq ι] {S : Finset ι} {v : ι→ℝ} {i j : ι}
    (inj : Set.InjOn v S) (hi : i∈S) (hj : j∈S) (ne : i≠j) :
    (v i-v j)*(derivative (Lagrange.basis S v j)).eval (v i)*nodalWeight S v i=nodalWeight S v j := by
  have p : (X-C (v j))*Lagrange.basis S v j=C (nodalWeight S v j)*nodal S v := by
    rw [basis_eq_prod_sub_inv_mul_nodal_div hj,←nodal_erase_eq_nodal_div hj,nodal_eq_mul_nodal_erase (v:=v) hj];ring
  have e := congrArg (fun P : ℝ[X] => P.derivative.eval (v i)) p
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,zero_mul,zero_add,
    eval_add,eval_mul,eval_C,eval_sub,eval_X,eval_basis_of_ne ne.symm hi] at e
  have wi := nodalWeight_eq_eval_derivative_nodal (v:=v) hi
  have nz := nodalWeight_ne_zero inj hi
  rw [wi] at nz
  have non : (nodal S v).derivative.eval (v i)≠0 := by intro z;rw [z,inv_zero] at nz;exact nz rfl
  rw [wi];rw [show (v i-v j)*(derivative (Lagrange.basis S v j)).eval (v i)=nodalWeight S v j*(nodal S v).derivative.eval (v i) by simpa using e]
  field_simp

/-- At the node with largest absolute barycentric weight the off-diagonal
differentiation coefficients are bounded by the reciprocal separation. -/
theorem small_slope {ι : Type*} [DecidableEq ι] (S : Finset ι) (hs : S.Nonempty) (v : ι→ℝ)
    (inj : Set.InjOn v S) (P : ℝ[X]) (degree : P.degree<S.card) {H m : ℝ} (mp : 0< m)
    (separated : ∀ i∈S,∀ j∈S,i≠j → m≤|v i-v j|) (z : ℝ)
    (thin : ∀ j∈S,|P.eval (v j)-z|≤H) :
    ∃ i∈S,m*|P.derivative.eval (v i)|≤S.card*(2*H) := by
  obtain ⟨i,hi,maximal⟩ := S.exists_max_image (fun j => |nodalWeight S v j|) hs
  refine ⟨i,hi,?_⟩
  let Q := P-C (P.eval (v i))
  have dg : Q.degree<S.card := (degree_sub_le _ _).trans_lt (max_lt degree (degree_C_le.trans_lt (by exact_mod_cast card_pos.2 hs)))
  have eq := Lagrange.eq_interpolate (v:=v) inj dg
  have d := congrArg (fun q : ℝ[X] => q.derivative.eval (v i)) eq
  simp only [Q,derivative_sub,derivative_C,sub_zero,interpolate_apply,derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C,eval_sub] at d
  have hp : 0≤H := (abs_nonneg _).trans (thin i hi)
  rw [d]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) mp.le).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _j ∈ S,2*H := by
      apply sum_le_sum
      intro j hj
      by_cases e : i=j
      · subst j;simp [hp]
      have dist := separated i hi j hj e
      have mag := congrArg abs (off_diagonal inj hi hj e)
      rw [abs_mul,abs_mul] at mag
      have wi := abs_pos.2 (nodalWeight_ne_zero inj hi)
      have one : |v i-v j| * |(derivative (Lagrange.basis S v j)).eval (v i)|≤1 := by
        apply (mul_le_mul_iff_left₀ wi).1
        rw [mag,one_mul];exact maximal j hj
      have mc := (mul_le_mul_of_nonneg_right dist (abs_nonneg _)).trans one
      have range : |P.eval (v j)-P.eval (v i)|≤2*H := by
        have tri := dist_triangle_right (P.eval (v j)) (P.eval (v i)) z
        simp only [Real.dist_eq] at tri
        linarith [thin j hj,thin i hi]
      rw [abs_mul]
      calc
        _ = (m*|(derivative (Lagrange.basis S v j)).eval (v i)|) * |P.eval (v j)-P.eval (v i)| := by ring
        _ ≤ 1*(2*H) := mul_le_mul mc range (abs_nonneg _) (by norm_num)
        _ = _ := one_mul _
    _ = _ := by simp

/-- A congruence class with modulus m contains at most d admissible
abscissae whenever the derivative exceeds 2(d+1) times the strip width
per m. This counts arbitrary real polynomials on integer inputs. -/
theorem lattice (U : Finset ℤ) (P : ℝ[X]) (d m : ℕ) (mp : 0< m) (deg : P.natDegree≤d)
    {H c : ℝ} (width : (d+1:ℕ)*(2*H)<(m:ℝ)*c) (z : ℝ)
    (thin : ∀ x∈U,|P.eval (x:ℝ)-z|≤H) (slope : ∀ x∈U,c≤|P.derivative.eval (x:ℝ)|) :
    U.card≤m*d := by
  classical
  let : NeZero m := ⟨mp.ne'⟩
  let f (x : ℤ) := (x:ZMod m)
  have fiber (b : ZMod m) : (U.filter (fun x => f x=b)).card≤d := by
    by_contra! big
    obtain ⟨S,sub,sz⟩ := exists_subset_card_eq big
    have sh : S.Nonempty := card_pos.1 (sz ▸ Nat.succ_pos d)
    have inc (x) (hx : x∈S) : x∈U := (mem_filter.1 (sub hx)).1
    have dc : P.degree<S.card := by
      rw [sz]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le deg)
    have apart (x) (hx : x∈S) (y) (hy : y∈S) (ne : x≠y) : (m:ℝ)≤|(x:ℝ)-y| := by
      have eq : f x=f y := (mem_filter.1 (sub hx)).2.trans (mem_filter.1 (sub hy)).2.symm
      have dv : (m:ℤ)∣x-y := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by rw [Int.cast_sub,sub_eq_zero];exact eq)
      have mag := Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 ne)) (Int.natAbs_dvd_natAbs.2 dv)
      simp only [Int.natAbs_natCast] at mag
      simpa only [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] using (Nat.cast_le.2 mag : (m:ℝ)≤(x-y).natAbs)
    obtain ⟨i,hi,bnd⟩ := small_slope S sh (fun z : ℤ => (z:ℝ)) (Int.cast_injective.injOn) P dc
      (by exact_mod_cast mp : 0<(m:ℝ)) apart z (fun x hx => thin x (inc x hx))
    rw [sz] at bnd
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (slope i (inc i hi)) (Nat.cast_nonneg m)).trans bnd)) width
  calc
    _ = ∑ b : ZMod m,(U.filter (fun x => f x=b)).card := by rw [sum_card_fiberwise_eq_card_filter];simp
    _ ≤ ∑ _b : ZMod m,d := sum_le_sum (fun b _ => fiber b)
    _ = _ := by simp

#print axioms lattice
#print axioms small_slope
end ThreeCubesResearch.HBMTranslatedLagrangeStrip
