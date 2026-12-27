import Dec27StepIncidence
import Dec27ReciprocalColor
import InertPrimeCancellation

/-! Two prescribed sums of two cubes sharing the first cube, in every large prime field. -/
namespace ThreeCubesResearch.CubicStep

variable {p : ℕ} [Fact p.Prime] {A B : ZMod p}

private theorem distinct_pair (hp : 3000012<p) (hA : A≠0) (hB : B≠0)
    (hAB : A≠B) :
    ∃ w f g : ZMod p, w≠0 ∧ f≠0 ∧ g≠0 ∧ w^3+f^3=A ∧ w^3+g^3=B := by
  have np : ¬3∣p := fun h =>
    (show p≠3 by omega) ((Nat.prime_dvd_prime_iff_eq (by decide) Fact.out).mp h).symm
  have ex : ∃ x∈domain A B, (∃ w, w^3=x) ∧ (∃ f, f^3=x-A) ∧ (∃ g, g^3=x-B) := by
    by_cases h : p%3=2
    · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(domain A B).card by
        have := domain_size A B
        omega)
      have hc := (InertPrimeCancellation.cube_bijective h).surjective
      exact ⟨x,hx,hc _,hc _,hc _⟩
    · rw [Nat.dvd_iff_mod_eq_zero] at np
      have hm : p=3*(p/3)+1 := by omega
      obtain ⟨x,hx,h1,h2,h3⟩ := simultaneous hm hp hA hB hAB
      have he : 3*(p/3)=p-1 := by omega
      exact ⟨x,hx,ReciprocalPlane.unit_cube he h1,ReciprocalPlane.unit_cube he h2,ReciprocalPlane.unit_cube he h3⟩
  obtain ⟨x,hx,⟨w,hw⟩,⟨f,hf⟩,g,hg⟩ := ex
  obtain ⟨h1,h2,h3⟩ := domain_ne hx
  refine ⟨w,-f,-g,?_,neg_ne_zero.mpr ?_,neg_ne_zero.mpr ?_,?_,?_⟩
  · intro he;apply h1;simpa [he] using hw.symm
  · intro he;apply h2;simpa [he] using hf.symm
  · intro he;apply h3;simpa [he] using hg.symm
  · linear_combination hw-hf
  · linear_combination hw-hg

private theorem single (hp : 3000012<p) (A : ZMod p) :
    ∃ w f : ZMod p, w≠0 ∧ f≠0 ∧ w^3+f^3=A := by
  by_cases hA : A=0
  · exact ⟨1,-1,one_ne_zero,neg_ne_zero.mpr one_ne_zero,by rw [hA];ring⟩
  obtain ⟨B,hB⟩ := Finset.card_pos.mp (show 0<(domain A A).card by
    have := domain_size A A
    omega)
  obtain ⟨b,b',_⟩ := domain_ne hB
  obtain ⟨w,f,_,nw,nf,_,e,_⟩ := distinct_pair hp hA b (sub_ne_zero.mp b').symm
  exact ⟨w,f,nw,nf,e⟩

theorem pair (hp : 3000012<p) (A B : ZMod p) :
    ∃ w f g : ZMod p, w≠0 ∧ f≠0 ∧ g≠0 ∧ w^3+f^3=A ∧ w^3+g^3=B := by
  by_cases hA : A=0
  · obtain ⟨w,g,nw,ng,e⟩ := single hp B
    exact ⟨w,-w,g,nw,neg_ne_zero.mpr nw,ng,by rw [hA];ring,e⟩
  by_cases hB : B=0
  · obtain ⟨w,f,nw,nf,e⟩ := single hp A
    exact ⟨w,f,-w,nw,nf,neg_ne_zero.mpr nw,e,by rw [hB];ring⟩
  by_cases h : A=B
  · obtain ⟨w,f,nw,nf,e⟩ := single hp A
    exact ⟨w,f,f,nw,nf,nf,e,e.trans h⟩
  exact distinct_pair hp hA hB h

#print axioms pair
end ThreeCubesResearch.CubicStep
