import Dec30QCFlagCertify
import Dec30QCFlagAdjust
import Dec30QCOrbitIff

/-! Every ordered representation with the marked pair sum prime to three admits a nondegenerate divisor certificate. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

open FX.Unitary NormGrid

theorem lift {n x y z : ℤ} (hn : ¬∃ u : ℤ, u^3=n)
    (he : x^3+y^3+z^3=n) (hs : ¬3 ∣ y+z) :
    ∃ (d : Key) (L : ℤ), Test n d L (y+z) ∧
      d.T*x=L+d.A*(y+z) ∧ d.T^2*y=d.Y L (y+z) := by
  obtain ⟨k,hk,hu⟩ := choose_k x hs
  have eq : (beta y z).re^3+(beta y z).im^3+x^3=n := by
    change y^3+z^3+x^3=n
    linear_combination he
  have hb : beta y z ≠ 0 := by rintro h; rw [h] at eq; exact hn ⟨x,by simpa using eq⟩
  obtain ⟨q,S,hbnd,hd,hN⟩ := adjusted hn eq (seed k)
  let B := minus (sc ((beta y z).norm:Eis) (seed k)) 3 S
  let g := Sim.rotated B
  have hm := norm_beta_one hs
  have h : Shape B k := initial hm k S
  have hq := h.multiplier hm hN
  have nq : q ≠ 0 := by intro r; rw [r,norm_formula] at hq; norm_num at hq
  have hg : Shape g k := by
    constructor
    · exact h.r
    · simp [g,Sim.rotated,h.s]
    · simp [g,Sim.rotated,h.t,j_fix]
  have hr := Sim.rotation n x B
  obtain ⟨a,b,c,ht,h₁,h₂,h₃⟩ := frame nq he (hr.2.trans hN) hb (hr.1.symm ▸ hd)
  have digits₀ := digits (hg.packed n) hm h₁ h₂ h₃
  let d := ofColumn q a b c
  exact ⟨d,d.T*x-d.A*(y+z),certifies ht digits₀ he hbnd hq hs hk hu,
    by ring,ht.marked_pair.1.symm⟩

theorem ordered_iff {n : ℤ} (hn : ¬∃ u : ℤ, u^3=n) (x y z : ℤ) :
    x^3+y^3+z^3=n ∧ ¬3 ∣ y+z ↔
    ∃ (d : Key) (L : ℤ), Test n d L (y+z) ∧
      d.T*x=L+d.A*(y+z) ∧ d.T^2*y=d.Y L (y+z) := by
  refine ⟨fun h => lift hn h.1 h.2,?_⟩
  rintro ⟨d,L,h,hx,hy⟩
  obtain ⟨a,b,c,eq,he,ha,hb⟩ := h.recovers
  have t : d.T ≠ 0 := by have := h.ct; omega
  have e : x=a := mul_left_cancel₀ t (hx.trans ha.symm)
  have f : y=b := mul_left_cancel₀ (pow_ne_zero 2 t) (hy.trans hb.symm)
  have g : z=c := by omega
  exact ⟨by rw [e,f,g]; exact eq,h.ee⟩

#print axioms lift
#print axioms ordered_iff

end Flag

end ThreeCubesResearch.QC
