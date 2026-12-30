import Dec27MarkedRows

/-! Unbounded quadratic pairs and a cubic difference linear in the first Pell coordinate. -/

namespace ThreeCubesResearch.NX
open MarkedShift

set_option maxHeartbeats 2000000

namespace FixedPair

def F (s : ℤ) := s^2-6*s+4
def G (s : ℤ) := s^2-9*s+19
def x (d l s : ℤ) := -(3*d*l^2*F s)
def H (d l s w : ℤ) := 6*d*l^3*w*G s
def offset (n d l s : ℤ) := 2*d^3-n-729*d^3*l^6*(2*s-11)

variable {n d l s w j : ℤ}

theorem difference (s : ℤ) : (F s)^3-(s^2+1)*(G s)^2=27*(2*s-11) := by
  unfold F G
  ring

theorem positive_solution (m : ℕ) :
    ∃ u w : ℤ, (m:ℤ)<u ∧ 0<w ∧ u^2+1=2*w^2 := by
  induction m with
  | zero => exact ⟨1,1,by decide,one_pos,by decide⟩
  | succ m ih =>
    obtain ⟨u,w,i,k,p⟩ := ih
    exact ⟨3*u+4*w,2*u+3*w,by omega,by omega,by linear_combination p⟩

theorem signed_solution {σ : ℤ} (hs : σ^2=1) (Z : ℤ) :
    ∃ s w : ℤ, Z<σ*s ∧ 0<w ∧ s^2+1=2*w^2 := by
  obtain ⟨u,w,i,k,p⟩ := positive_solution Z.toNat
  exact ⟨σ*u,w,by rw [←mul_assoc,←sq,hs,one_mul];omega,k,by rw [mul_pow,hs,one_mul,p]⟩

theorem row (p : s^2+1=2*w^2) (e : offset n d l s=6*d*j) :
    HitRow n 1 (x d l s) (2*d) (H d l s w) (12*j) := by
  have hz : 3*(2*d)*((H d l s w)^2-4*j)=4*(n-(x d l s)^3)-(2*d)^3 := by
    unfold x H
    unfold offset at e
    linear_combination -108*d^3*l^6*difference s -108*d^3*l^6*(G s)^2*p+4*e
  let y := d+3*d*l^3*w*G s
  let z := d-3*d*l^3*w*G s
  have he : H d l s w=2*y-2*d := by unfold H y;ring
  refine ⟨j,one_dvd _,rfl,⟨?_,hz⟩,y,z,by unfold y z;ring,by unfold H y z;ring,?_⟩
  · exact Int.modEq_iff_dvd.mpr ⟨2*d*y-y^2+j,by rw [he];ring⟩
  rw [he] at hz
  rw [show z=2*d-y by unfold y z;ring]
  linarith only [hz]

#print axioms difference
#print axioms signed_solution
#print axioms row

end FixedPair

end ThreeCubesResearch.NX
