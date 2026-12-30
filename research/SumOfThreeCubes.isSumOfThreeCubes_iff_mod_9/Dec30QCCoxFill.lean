import Dec30QCCoxBase

/-! Filling a mixed row over a domain. The two moduli may have a common divisor. -/
namespace ThreeCubesResearch.QC

namespace Cox

open NormGrid

variable {K : Type*} [CommRing K] [IsDomain K]
variable {n x y z l m c : K} {P D U T : Vec K}

omit [IsDomain K] in
theorem pair_divisor (he : x^3+y^3+z^3=n) : y+z ∣ n-x^3 :=
  ⟨y^2-y*z+z^2,by linear_combination -he⟩

theorem cross (he : x^3+y^3+z^3=n) (h₀ : y+z ≠ 0) (hl : l ≠ 0)
    (p : N n P=l*(y+z)) (hP : y+z ∣ ev x P) (u : mul n P U=sc l (plane (x+y+z))) :
    x+z ∣ ev y U := by
  have hu : sc (y+z) U=mul n (plane (x+y+z)) (adj n P) := by
    apply sc_inj' hl
    rw [sc_sc,←p,←cancel_adj n P U,u,mul_sc]
  obtain ⟨A,hA⟩ := divides_adjoint (pair_divisor he) hP
  let J := adj n P
  have hs : -x*J.s+J.r=(y+z)*A.s := by
    simpa [thetaSub,mul,sc,J] using congrArg Vec.s hA
  have ht : -x*J.t+J.s=(y+z)*A.t := by
    simpa [thetaSub,mul,sc,J] using congrArg Vec.t hA
  change sc (y+z) U=mul n (plane (x+y+z)) J at hu
  refine ⟨A.s+(x+y)*A.t+(x+y-z)*J.t,?_⟩
  apply mul_left_cancel₀ h₀
  rw [←sc_ev,hu,eval_mul]
  simp only [plane,ev]
  linear_combination (x+z)*hs+(x+z)*(x+y)*ht+J.t*he

theorem fill (he : x^3+y^3+z^3=n) (h₀ : y+z ≠ 0) (h₁ : x+z ≠ 0)
    (hl : l ≠ 0) (hm : m ≠ 0)
    (p : N n P=l*(y+z)) (d : N n D=m*(x+z)) (hP : y+z ∣ ev x P) (hD : x+z ∣ ev y D)
    (u : mul n P U=sc l (plane (x+y+z))) (t : mul n D T=sc (m*c) (plane (x+y+z))) :
    ∃ V, mul n D V=sc m U ∧ sc c (mul n P V)=sc l T := by
  obtain ⟨V,hV⟩ := Flag.Solid.between (pair_divisor (x:=y) (y:=x) (n:=n)
    (by rw [add_comm (y^3),he])) hD (cross he h₀ hl p hP u)
  have a : mul n D V=sc m U := by
    apply sc_inj' h₁
    rw [NormGrid.mul_comm,←mul_sc,←hV,adj_cancel,d,sc_sc,_root_.mul_comm (x+z)]
  refine ⟨V,a,cancel (P:=D) (by rw [d]; exact mul_ne_zero hm h₁) ?_⟩
  rw [sc_mul,swap n D P,a,sc_mul,u,sc_mul,t,sc_sc,sc_sc,sc_sc]
  congr 1
  ring

#print axioms cross
#print axioms fill

end Cox

end ThreeCubesResearch.QC
