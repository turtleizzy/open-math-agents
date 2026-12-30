import Dec30NXSequence
import Dec30NXLeading

/-! The degree drop from eighteen to thirteen in the first factor. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace SplitShift.Run

variable {n M σ : ℤ} (r : Run n M σ)

def P (i : ℕ) := r.α*i+r.p
def L (i : ℕ) := r.B i^3*n-r.P i*r.t i
noncomputable def bb := (n:ℝ)^2*r.α^6/r.C₀
noncomputable def uu := (n:ℝ)^3*r.g^12*r.α^5/r.C₀
noncomputable def tt := r.uu*r.bb^2/(r.g:ℝ)^12
noncomputable def ll := (-(r.D:ℝ)*r.α*r.bb^2)/(r.C₀*(r.g:ℝ)^12)

theorem lP : Leading 1 r.P r.α := Leading.linear _ _

theorem lB : Leading 6 r.B r.bb := by
  have f := ((r.lP.pow 6).scale (n^2)).add (Leading.small (r.g^9) (by decide))
  have t := f.over r.hc (h:=r.B) (fun i => (r.step i).param.den)
  simpa only [Int.cast_pow,add_zero,bb] using t

theorem lu : Leading 5 r.u r.uu := by
  have f := ((r.lP.pow 5).scale (n^3*r.g^12)).add (Leading.small r.D (by decide))
  have t := f.over r.hc (h:=r.u) (fun i => (r.step i).param.aux)
  simpa only [Int.cast_pow,Int.cast_mul,add_zero,uu] using t

theorem lt_ : Leading 17 r.t r.tt := by
  have p := (r.lB.scale r.C₀).add (Leading.small (2*r.g^9) (by decide))
  have z := (((r.lP.pow 2).scale n).mul p).pad (j:=17) (by decide)
  have f := (r.lu.mul (r.lB.pow 2)).add z
  have t := f.over (pow_pos r.hg 12) (h:=r.t) (fun i => (r.step i).param.lift)
  simpa only [Int.cast_pow,add_zero,tt] using t

theorem lL : Leading 13 r.L r.ll := by
  have p := (r.lB.scale r.C₀).add (Leading.small (2*r.g^9) (by decide))
  have z := (((r.lP.pow 3).scale (n*r.C₀)).mul p).pad (j:=13) (by decide)
  have l := (Leading.small (n*r.g^21) one_ne_zero).sub (r.lP.scale r.D)
  have f := (l.mul (r.lB.pow 2)).sub z
  have t := f.over (mul_pos r.hc (pow_pos r.hg 12)) (h:=r.L)
    (fun i => (r.step i).param.small)
  simpa only [Int.cast_mul,Int.cast_pow,zero_sub,sub_zero,neg_mul,ll] using t

#print axioms lB
#print axioms lt_
#print axioms lL
end SplitShift.Run

end ThreeCubesResearch.NX
