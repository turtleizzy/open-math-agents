import Dec28SampleCast

/-! Normalize both norm polynomials at each sample point by exact rational identities. -/
namespace ThreeCubesResearch.SampleHeight

open CubicBalance.SkewAlgebra

theorem changes {n k C D u v w x e : ℚ} (ne : e≠0) (nk : k≠0)
    (hn : n=k^3*x) (hc : e^2*C=k^4*a x) (hd : e^2*D=k^3*delta x)
    (hu : e*u= -k^2) (hv : e*v=2*k) (hw : e*w=2) (t : ℚ) :
    let y := e/k^2*t
    gBlock n C D t=k^36/e^18*evalG x (y^2) ∧
    realBlock n C D t u v w=k^24/e^12*evalE x (y^2) ∧
    imagBlock n C D t u v w=k^24/e^12*(y*evalI x (y^2)) := by
  let y := e/k^2*t
  have ht : e*t=k^2*y := by unfold y;field_simp
  have g := gBlock_scale n C D t e
  have b := realBlock_scale n C D t u v w e
  have c := imagBlock_scale n C D t u v w e
  rw [hc,hd,ht,hn,gBlock_eq] at g
  rw [hc,hd,ht,hu,hv,hw,hn,realBlock_eq] at b
  rw [hc,hd,ht,hu,hv,hw,hn,imagBlock_eq] at c
  dsimp only
  rw [hn]
  refine ⟨?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 18 ne),mul_comm]
    exact g.symm
  · rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 12 ne),mul_comm]
    exact b.symm
  rw [show (k^24/e^12)*(e/k^2*t*evalI x ((e/k^2*t)^2)) =
    (k^24*(y*evalI x (y^2)))/e^12 from div_mul_eq_mul_div ..,
    eq_div_iff (pow_ne_zero 12 ne),mul_comm]
  exact c.symm

#print axioms changes

end ThreeCubesResearch.SampleHeight
