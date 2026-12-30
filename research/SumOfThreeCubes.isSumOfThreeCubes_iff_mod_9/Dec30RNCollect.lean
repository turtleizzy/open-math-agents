import Dec30RNMarks

/-! Collecting independent marks and comparing them with all translated digit pairs. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}

variable {w : K.Plan} {v : Trip ℤ}

theorem collect_marks (K : Pack A) (t : prim d v) :
    (K.Gd d:ℝ) * (∑ x, marks K d v x) = Fintype.card K.Base * charge K d v := by
  have h := prod_congr (s₁:=univ) rfl (fun i (_ : i ∈ (univ : Finset K.P)) => local_mark t i)
  rw [prod_mul_distrib,prod_mul_distrib,← prod_filter,← prod_filter,
    Fintype.prod_sum,← Nat.cast_prod,← Nat.cast_prod] at h
  rw [Fintype.card_pi]
  exact h

theorem marks_all (K : Pack A) (L : ℕ) (t : prim d v) :
    (K.Gd d:ℝ) * (∑ x : K.Sample L, marks K d v x.1) =
    Fintype.card (K.Sample L) * (charge K d v) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  rw [mul_left_comm,collect_marks K t]
  simp only [Pack.Sample,Fintype.card_prod,Nat.cast_mul,Pack.Base]
  ring

theorem less_marks (hd : 0 < d) (dl : d ∣ L) (t : prim d v) (w : K.Plan) :
    ((hit w L d v).card:ℝ) * K.S d ≤ ∑ x : K.Sample L, marks K d v x.1 := by
  obtain ⟨r,s,b⟩ := t
  let I := hit w L d v
  let f : (I × Fin (K.S d)) → K.Sample L := fun y => move r s y.1.val y.2
  have inj : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    change move r s x.val i = move r s y.val j at h
    have a := slide dl b x.property i
    rw [h] at a
    have e : i=j := recover_step hd (a.symm.trans (slide dl b y.property j))
    subst j
    exact Prod.ext (Subtype.ext (move_inj r s i h)) rfl
  calc
    _ = ∑ x ∈ univ.image f, marks K d v x.1 := by
      rw [sum_image (fun _ _ _ _ h => inj h)]
      have a (x : I × Fin (K.S d)) : marks K d v (f x).1 = 1 :=
        marks_one (x:=x.1.val) (w:=w) x.1.property
      simp [a,Fintype.card_prod,I]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => marks_nonneg _

#print axioms less_marks
#print axioms marks_all

end
end ThreeCubesResearch.RN
