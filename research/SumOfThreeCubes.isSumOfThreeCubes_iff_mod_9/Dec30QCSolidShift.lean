import Dec30QCSolidGram
import Dec30QCFlagFrame

/-! Cubic interpolation on a line of lattice vectors works simultaneously in the three packet coordinates. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open NormGrid

def shift (g : Vec Eis) (t : ℤ) (v : Vec Eis) : Vec Eis :=
  ⟨g.r+(t:Eis)*v.r,g.s+(t:Eis)*v.s,g.t+(t:Eis)*v.t⟩

def coef (p : Eis) (f : ℤ → Eis) :=
  3*(p^2-2*p-1)*f 0-3*(p+1)*(p-2)*f 1-
  (p-1)*(p-2)*f (-1)+(p+1)*(p-1)*f 2

def change6 (p : ℤ) (f : ℤ → Eis) := 6*(f p-f 0)-(p:Eis)*coef p f

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem interpolate (n p : ℤ) (g v : Vec Eis) :
    let D := fun l : Vec Eis → Eis => change6 p (fun t => l (packet n (shift g t v)))
    D Vec.r=0 ∧ D Vec.s=0 ∧ D Vec.t=0 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    simp only [change6,coef,packet,block,shift,sc,mul,adj,bar,
      star_add,star_mul,star_intCast]
    push_cast
    ring

theorem propagate {p : ℕ} {m u v w : Eis} {f : ℤ → Eis} {n : ℤ} {g d : Vec Eis}
    (hm : m ≠ 0) (hp : p.Prime) (hp6 : ¬(p:ℤ) ∣ 6)
    (eq : ∀ t : ℤ, let a := packet n (shift g t d)
                   m*f t=u*a.r+v*a.s+w*a.t)
    (hz : (p:Eis) ∣ f 0) : (p:Eis) ∣ f p := by
  have h : change6 (p:ℤ) f=0 := by
    obtain ⟨a,b,c⟩ := interpolate n (p:ℤ) g d
    apply mul_left_cancel₀ hm
    unfold change6 coef at a b c ⊢
    linear_combination u*a+v*b+w*c+6*eq p-
      (6+3*(p:Eis)*((p:Eis)^2-2*(p:Eis)-1))*eq 0+
      3*(p:Eis)*((p:Eis)+1)*((p:Eis)-2)*eq 1+
      (p:Eis)*((p:Eis)-1)*((p:Eis)-2)*eq (-1)-
      (p:Eis)*((p:Eis)+1)*((p:Eis)-1)*eq 2
  refine cancel_int (prime hp) hp6 ?_
  rw [Int.cast_natCast,Int.cast_ofNat,show 6*f p=6*f 0+(p:Eis)*coef p f by
    unfold change6 at h; push_cast at h; linear_combination h]
  exact dvd_add (dvd_mul_of_dvd_right hz _) (dvd_mul_right _ _)

#print axioms interpolate
#print axioms propagate

end Flag.Solid

end ThreeCubesResearch.QC
