import Dec30QCTunnelWeights
import Dec30QCTunnelRelation

/-! Every projected vector lifts after a common dilation, with a determinant bound. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

open Rotor RootBarrier

theorem alpha_eq (h : Anchor n D A U B F) :
    alpha A D U=(A-D • U) 1*RootBarrier.slope A U 1+
      (A-D • U) 2*RootBarrier.slope A U 2 := by
  have hp := h.plane
  unfold polar at hp
  unfold alpha polar RootBarrier.slope
  linear_combination (U 0)^2*hp

theorem cell.change (h : cell A F X v) (z : Anchor n D A U (X^2) F) :
    Switch.Lattice A U (X^2) v.1 v.2 :=
  Switch.Lattice.lower h (dvd_refl _) z.near

theorem Keys.pick (h : Keys n D A F p q K) (pr : Primes p q)
    (mx : Smooth p q X) (z : Anchor n D A U (X^2) F) (l : cell A F X v) :
    ∃ t : ℤ, Pick A U (X^2) t (K*v.1) (K*v.2) := by
  have px := smooth_pos pr mx
  obtain ⟨m,d,e⟩ := Switch.dual (by positivity) (h (mx.pow 2) z)
  obtain ⟨s,r⟩ := l.change z
  let W := A-D • U
  let t := m*(v.1*W 1+v.2*W 2)
  rw [alpha_eq z] at e
  refine ⟨t,⟨v.1*d+m*W 2*s,?_⟩,⟨v.2*d-m*W 1*s,?_⟩⟩
  · unfold t W
    linear_combination v.1*e+m*(A-D • U) 2*r
  · unfold t W
    linear_combination v.2*e-m*(A-D • U) 1*r

theorem Keys.area (h : Keys n D A F p q K) (pr : Primes p q)
    (mx : Smooth p q X) (z : Anchor n D A U (X^2) F)
    (a : cell A F X u) (b : cell A F X v) :
    (X:ℤ)^2 ∣ K*Tunnel.area u v := by
  obtain ⟨t,s⟩ := h.pick pr mx z a
  obtain ⟨i,hi⟩ := s.left
  obtain ⟨j,hj⟩ := s.right
  obtain ⟨k,hk⟩ := b.change z
  rw [← Nat.cast_pow]
  refine ⟨v.2*i-v.1*j-t*k,?_⟩
  unfold Tunnel.area
  linear_combination v.2*hi-v.1*hj-t*hk

theorem Keys.restrict (h : Keys n D A F p q K) (pr : Primes p q) (f : Row n F)
    (s : Slow 1 3 F) {r : ℕ} (hp : r.Prime) (cp : MeshSharp.AtPrime F r D A) :
    Restricted p q A F K := by
  obtain ⟨M,J,b⟩ := Budget.exists s D A 1
  intro X mx u v a d
  obtain ⟨U,z⟩ := anchor f b hp cp (pow_pos (smooth_pos pr mx) 2)
  exact h.area pr mx z a d

#print axioms Keys.pick
#print axioms Keys.restrict

end
end Tunnel

end ThreeCubesResearch.QC
