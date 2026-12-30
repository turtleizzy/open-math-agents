import Dec30QCFlagFrame
import Dec30QCFlagThree
import Dec30QCFlagRound

/-! One freely chosen nonzero digit survives both the rotation and the cubic adjugate. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

open FX.Unitary NormGrid

def seed (k : ℤ) : Vec Eis := ⟨1,0,k*(W-star W)⟩

structure Shape (B : Vec Eis) (k : ℤ) : Prop where
  r : ρ B.r=1
  s : ρ B.s=0
  t : ρ B.t=j k

theorem initial {b : Eis} (hm : (b.norm:ZMod 3)=1) (k : ℤ) (S : Vec Eis) :
    Shape (minus (sc (b.norm:Eis) (seed k)) 3 S) k := by
  constructor <;> simp [minus,sc,seed,j,red_star,map_ofNat,three_zero,cast_norm_one hm]

namespace Shape
variable {g : Vec Eis} {k : ℤ} (h : Shape g k)
include h

theorem norm (n : ℤ) : ρ (N (n:Eis) g)=1 := by
  have hj : j k ^3=0 := by rw [pow_succ,j_sq,zero_mul]
  simp [N,h.r,h.s,h.t,hj]

theorem multiplier {n : ℤ} {q b : Eis}
    (hm : (b.norm:ZMod 3)=1) (hn : N (n:Eis) g=q*b) :
    (q.norm:ZMod 3)=1 := by
  have w := h.norm n
  rw [hn,map_mul] at w
  have u : ρ q*star (ρ q)=1 := by
    have y := congrArg (fun z : E 3 => z*star z) w
    rw [star_mul,star_one,one_mul] at y
    have r := cast_norm_one hm
    rw [red_norm] at r
    linear_combination y - ρ q*star (ρ q)*r
  exact (norm_re (m:=1) (by rw [Int.cast_one]; exact u)).trans (Int.cast_one)

theorem packed (n : ℤ) : Shape (packet n g) k := by
  have hj : -j k - j k=j k := by linear_combination -j k * three_zero
  constructor <;> simp [packet,block,sc,mul,adj,bar,red_star,h.r,h.s,h.t,j_star,j_sq]
  all_goals
    first | linear_combination hj | linear_combination (n:E 3)*j_sq k

end Shape

#print axioms initial
#print axioms Shape.multiplier
#print axioms Shape.packed

end Flag

end ThreeCubesResearch.QC
