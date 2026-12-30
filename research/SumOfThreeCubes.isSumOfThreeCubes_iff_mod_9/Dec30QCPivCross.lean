import Dec30QCCoxBase

/-! The mixed product remains divisible with any residual divisible by both factors as a product. -/
namespace ThreeCubesResearch.QC

namespace Piv

open NormGrid Cox

section

variable {K : Type*} [CommRing K] [IsDomain K]
variable {n x y z l m e : K} {P D U : Vec K}

theorem cross (h : x^3+y^3+z^3-n=(y+z)*(x+z)*e) (hs : y+z ≠ 0) (hl : l ≠ 0)
    (p : N n P=l*(y+z)) (hP : y+z ∣ ev x P) (u : mul n P U=sc l (plane (x+y+z))) :
    x+z ∣ ev y U := by
  have hu : sc (y+z) U=mul n (plane (x+y+z)) (adj n P) := by
    apply sc_inj' hl
    rw [sc_sc,←p,←cancel_adj n P U,u,mul_sc]
  have d : y+z ∣ n-x^3 := ⟨y^2-y*z+z^2-(x+z)*e,by linear_combination -h⟩
  obtain ⟨V,hV⟩ := divides_adjoint d hP
  let J := adj n P
  have a : -x*J.s+J.r=(y+z)*V.s := by
    simpa [thetaSub,mul,sc,J] using congrArg Vec.s hV
  have b : -x*J.t+J.s=(y+z)*V.t := by
    simpa [thetaSub,mul,sc,J] using congrArg Vec.t hV
  change sc (y+z) U=mul n (plane (x+y+z)) J at hu
  refine ⟨V.s+(x+y)*V.t+(x+y-z+e)*J.t,?_⟩
  apply mul_left_cancel₀ hs
  rw [←sc_ev,hu,eval_mul]
  simp only [plane,ev]
  linear_combination (x+z)*a+(x+z)*(x+y)*b+J.t*h

theorem fill (h : x^3+y^3+z^3-n=(y+z)*(x+z)*e)
    (hs : y+z ≠ 0) (ht : x+z ≠ 0) (hl : l ≠ 0)
    (p : N n P=l*(y+z)) (d : N n D=m*(x+z)) (hP : y+z ∣ ev x P)
    (hD : x+z ∣ ev y D) (u : mul n P U=sc l (plane (x+y+z))) :
    ∃ H, mul n D H=sc m U := by
  have g : x+z ∣ n-y^3 := ⟨x^2-x*z+z^2-(y+z)*e,by linear_combination -h⟩
  obtain ⟨H,hH⟩ := Flag.Solid.between g hD (cross h hs hl p hP u)
  refine ⟨H,sc_inj' ht ?_⟩
  rw [NormGrid.mul_comm,←mul_sc,←hH,adj_cancel,d,sc_sc,_root_.mul_comm (x+z)]

end

#print axioms cross
#print axioms fill

end Piv

end ThreeCubesResearch.QC
