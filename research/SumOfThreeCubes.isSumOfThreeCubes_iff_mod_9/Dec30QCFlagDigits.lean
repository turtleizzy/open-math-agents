import Dec30QCFlagShape

/-! Controlling the three digits of the column at the ramified prime. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

open FX.Unitary NormGrid

structure Digits (a b c : Eis) (k : ℤ) : Prop where
  zero : (a.norm:ZMod 3)=0
  cube : ρ (a^3)=0
  unit : (c.norm:ZMod 3)=1
  lead : ((b*star c).re:ZMod 3)=k
  next : ((b*star c).im:ZMod 3)=2*(k:ZMod 3)

theorem digits {a b c β : Eis} {x k : ℤ} {L : Vec Eis} (hs : Shape L k)
    (hm : (β.norm:ZMod 3)=1)
    (ha : (β.norm:Eis)*a=star β*(L.s-W*x*L.t))
    (hb : (β.norm:Eis)*b=(β.norm:Eis)*L.t)
    (hc : (β.norm:Eis)*c=star W*x*L.s+W*(x:Eis)^2*L.t+L.r) :
    Digits a b c k := by
  have ea := congrArg ρ ha
  have eb := congrArg ρ hb
  have ec := congrArg ρ hc
  simp only [map_mul,map_sub,map_intCast,map_pow,map_add,hs.r,hs.s,hs.t,cast_norm_one hm,
    mul_zero,one_mul] at ea eb ec
  have u : ρ a= -(ρ (star β)*(x:E 3))*j k := by
    rw [ea]
    linear_combination -(ρ (star β)*(x:E 3))*j_fix k
  have v : ρ c=1+(x:E 3)^2*j k := by
    rw [ec]
    linear_combination (x:E 3)^2*j_fix k
  have h₁ : ρ a*star (ρ a)=(0:E 3) := by
    rw [u,star_mul,j_star]
    generalize -(ρ (star β)*(x:E 3))=t
    linear_combination -(t*star t)*j_sq k
  have h₂ : ρ c*star (ρ c)=(1:E 3) := by
    rw [v,star_add,star_one,star_mul,star_pow,star_intCast,j_star]
    linear_combination -(x:E 3)^4*j_sq k
  have h₃ : ρ (b*star c)=j k := by
    rw [map_mul,red_star,eb,v,star_add,star_one,star_mul,star_pow,star_intCast,j_star]
    linear_combination -(x:E 3)^2*j_sq k
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (norm_re (m:=0) (by rw [Int.cast_zero]; exact h₁)).trans (Int.cast_zero)
  · rw [map_pow,u,mul_pow,pow_succ (j k),j_sq,zero_mul,mul_zero]
  · exact (norm_re (m:=1) (by rw [Int.cast_one]; exact h₂)).trans (Int.cast_one)
  · exact (congrArg re h₃).trans (j_digits k).1
  · exact (congrArg im h₃).trans (j_digits k).2

#print axioms digits

end Flag

end ThreeCubesResearch.QC
