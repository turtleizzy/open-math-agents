import Dec30NXStepMany

/-! One residue of the cube variable makes all pair discriminants nonzero squares. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {p : ℕ} [hp : Fact p.Prime]

theorem values (N : ZMod p) {s : Finset (ZMod p)}
    (u : ∀ v ∈ s, v≠0) {r : ℕ} (w : s.card≤r)
    (q : 4<p) (b : cutoff r (3*r)<p) :
    ∃ z : ZMod p, z≠0 ∧ N-z^3≠0 ∧
      ∀ v ∈ s, ∃ t : ZMod p, t≠0 ∧ t^2=3*v*(4*(N-z^3)-v) := by
  let g : (ZMod p)[X] := X*(X^3-C N)*(∏ v ∈ s, test N v)
  have l := test_many q N u w
  have e : g≠0 := mul_ne_zero (mul_ne_zero X_ne_zero (X_pow_sub_C_ne_zero (by decide) _))
    (Finset.prod_ne_zero_iff.mpr fun v i => test_ne (units q).1 (units q).2 (u v i) _)
  have a : g.natDegree≤3*r+4 := by
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add natDegree_mul_le (natDegree_prod_le s (test N))).trans
    rw [natDegree_X,natDegree_X_pow_sub_C]
    have j := Finset.sum_le_sum (s:=s) (fun v _ => test_degree N v)
    rw [Finset.sum_const,smul_eq_mul] at j
    omega
  obtain ⟨z,h,f⟩ := simultaneous b (test N) s w l e a
  rw [show g=X*(X^3-C N)*(∏ v ∈ s, test N v) by rfl,eval_mul,eval_mul,eval_X,
    eval_sub,eval_pow,eval_X,eval_C,eval_prod] at h
  have i := left_ne_zero_of_mul h
  refine ⟨z,left_ne_zero_of_mul i,sub_ne_zero.mpr (sub_ne_zero.mp (right_ne_zero_of_mul i)).symm,?_⟩
  intro v j
  have a' := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) v j
  obtain ⟨t,r⟩ := f v j
  refine ⟨t,fun w => a' (by rw [r,w,zero_mul]),?_⟩
  rw [sq,←r,test_eval (units q).1]

theorem discriminants (N : ZMod p) {s : Finset (ZMod p)}
    (u : ∀ h ∈ s, h≠0) {r : ℕ} (w : s.card≤r)
    (q : 4<p) (b : cutoff r (3*r)<p) :
    ∃ z : ZMod p, z≠0 ∧ N-z^3≠0 ∧
      ∀ h ∈ s, ∃ t : ZMod p, t≠0 ∧ 4*(N-z^3)=h*(h^2+3*t^2) := by
  let v := s.image (fun h => h^3)
  have i : ∀ x ∈ v, x≠0 := by
    intro x j
    obtain ⟨h,w',rfl⟩ := Finset.mem_image.mp j
    exact pow_ne_zero 3 (u h w')
  obtain ⟨z,j,a,f⟩ := values N i (Finset.card_image_le.trans w) q b
  refine ⟨z,j,a,?_⟩
  intro h m
  obtain ⟨t,l,e⟩ := f (h^3) (Finset.mem_image_of_mem _ m)
  have n := u h m
  have k := (units q).2
  refine ⟨t/(3*h^2),div_ne_zero l (mul_ne_zero k (pow_ne_zero _ n)),?_⟩
  field_simp
  linear_combination -e

#print axioms discriminants

end Step

end ThreeCubesResearch.NX
