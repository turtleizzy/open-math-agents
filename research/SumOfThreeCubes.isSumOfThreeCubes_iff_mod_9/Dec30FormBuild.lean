import Dec30FormAdapt
import Dec30FormChart
import Dec30FormNecessary

/-! Construction of a normalized certificate from every primitive triple of nonzero coordinates. -/
namespace ThreeCubesResearch.Form

open Matrix ICN.Hessian
set_option maxHeartbeats 1300000

def Good (n : ℤ) : Prop :=
  ∃ a b c p q r s : ℤ, pivot n a b c p q r s≠0 ∧
    K n a b c p q r s=0 ∧ S n a b c p q r s=1

theorem chart {L : M ℤ} {n : ℤ} (h0 : forms L 0 0 0=n)
    (h1 : forms L 0 0 1=1) (h2 : forms L 0 0 2=0) :
    ∃ a b c p q r s : ℤ, forms L=tensor n a b c p q r s := by
  refine ⟨forms L 0 1 1,forms L 0 1 2,forms L 0 2 2,forms L 1 1 1,
    forms L 1 1 2,forms L 1 2 2,forms L 2 2 2,?_⟩
  have ht : forms L =
      ![!![forms L 0 0 0,forms L 0 0 1,forms L 0 0 2;
        forms L 0 0 1,forms L 0 1 1,forms L 0 1 2;
        forms L 0 0 2,forms L 0 1 2,forms L 0 2 2],
       !![forms L 0 0 1,forms L 0 1 1,forms L 0 1 2;
        forms L 0 1 1,forms L 1 1 1,forms L 1 1 2;
        forms L 0 1 2,forms L 1 1 2,forms L 1 2 2],
       !![forms L 0 0 2,forms L 0 1 2,forms L 0 2 2;
        forms L 0 1 2,forms L 1 1 2,forms L 1 2 2;
        forms L 0 2 2,forms L 1 2 2,forms L 2 2 2]] := by
    funext i
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [entry] <;> ring
  rw [h0,h1,h2] at ht
  exact ht

theorem build {X P : V ℤ} (hp : P ⬝ᵥ X=1) (hn : X 0*X 1*X 2≠0) :
    Good (X 0^3+X 1^3+X 2^3) := by
  obtain ⟨U,W,hd,hu,hw⟩ := adapted hp
  let L := basis3 X U W
  have h0 : forms L 0 0 0=X 0^3+X 1^3+X 2^3 := by
    simp [entry,L,basis3];ring
  have h1 : forms L 0 0 1=1 := by
    rw [← hu,vec3_dotProduct]
    simp [entry,L,basis3,squares];ring
  have h2 : forms L 0 0 2=0 := by
    rw [show forms L 0 0 2=squares X ⬝ᵥ W by
      rw [vec3_dotProduct];simp [entry,L,basis3,squares];ring]
    exact hw
  obtain ⟨a,b,c,p,q,r,s,he⟩ := chart h0 h1 h2
  have ht : (forms L 0).det≠0 := by
    rw [forms_det hd,Matrix.det_diagonal,Fin.prod_univ_three]
    exact hn
  have hk := forms_quartic hd
  have hr := forms_disc hd ht
  change quartic (forms L)=0 at hk
  change discT (forms L)=(forms L 0).det^2 at hr
  rw [he,tensor_quartic] at hk
  rw [he,tensor_det] at ht
  rw [he,tensor_det,tensor_disc,disc_of_K hk] at hr
  refine ⟨a,b,c,p,q,r,s,ht,hk,?_⟩
  exact mul_left_cancel₀ (pow_ne_zero 2 ht) (hr.trans (mul_one _).symm)

#print axioms build

end ThreeCubesResearch.Form
