import Dec30QCCoxRead

/-! Projection to one real cubic vector commutes with multiplication by a rotated factor. -/
namespace ThreeCubesResearch.QC

namespace Proj

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

def k (x : Eis) := x.re-2*x.im

/-- Write the inverse rotation as G + (2+ω)L with real coefficients.
The projection is L + θ G. -/
def read (n : ℤ) (P : Vec Eis) : Vec ℤ :=
  ⟨P.r.im+n*k (W*P.t),(star W*P.s).im+k P.r,(W*P.t).im+k (star W*P.s)⟩

theorem read_mul (n : ℤ) (A : Vec ℤ) (P : Vec Eis) :
    read n (mul (n:Eis) (turn A) P)=mul n A (read n P) := by
  apply Vec.ext <;> simp [read,k,turn,mul,W,re_mul,im_mul,star_mk] <;> ring

theorem read_sc (n a : ℤ) (P : Vec Eis) : read n (sc (a:Eis) P)=sc a (read n P) := by
  apply Vec.ext <;> simp [read,k,sc,W,re_mul,im_mul,star_mk] <;> ring

theorem read_delta (n : ℤ) (P Q : Vec Eis) :
    read n (delta P Q)=delta (read n P) (read n Q) := by
  apply Vec.ext <;> simp [read,k,delta,W,re_mul,im_mul,star_mk] <;> ring

theorem read_turn (n : ℤ) (P : Vec ℤ) :
    read n (turn P)=⟨n*P.t,P.r,P.s⟩ := by
  apply Vec.ext <;> simp [read,k,turn,W,re_mul,im_mul,star_mk]

theorem read_W (n : ℤ) (T : Vec ℤ) :
    read n (sc W (liftE T))=⟨T.r+n*T.t,-2*T.r,T.s-T.t⟩ := by
  apply Vec.ext <;> simp [read,k,sc,W,liftE,re_mul,im_mul,star_mk] <;> ring_nf
  simp

theorem read_scalar (n : ℤ) (u : Eis) :
    read n (scalar u)=⟨u.im,u.re-2*u.im,0⟩ := by simp [read,k,scalar]

theorem read_diff (n a : ℤ) :
    read n (sc (W-1) (scalar (a:Eis)))=⟨a,-3*a,0⟩ := by
  rw [sc_scalar,read_scalar]
  apply Vec.ext <;> simp [W,re_mul,im_mul]
  ring

theorem turn_adj (n : ℤ) (P : Vec ℤ) : turn (adj n P)=adj (n:Eis) (turn P) := by
  apply Vec.ext <;> simp only [turn,adj,Int.cast_sub,Int.cast_pow,Int.cast_mul]
  · linear_combination (n:Eis)*P.s*P.t*Wnorm
  · linear_combination -(n:Eis)*(P.t:Eis)^2*Z2
  · linear_combination -(P.s:Eis)^2*W2

#print axioms turn_adj
#print axioms read_mul
#print axioms read_turn
#print axioms read_W

end Proj

end ThreeCubesResearch.QC
