import Dec30QCTunnelExact
import Dec30QCTunnelCross

/-! Three centers provide an exact table on every grid with two exceptions. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

open Rotor
attribute [local instance] Rotor.threeSize

variable {P : Base} {J H S m : ℕ} {r s t : ℤ}

theorem make (f : Row n F) (s : RootBarrier.Slow 1 3 F)
    (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (pa : Free P p) (qa : Free P q) (pr : Primes p q)
    (pk : 0 < K) (pl : 0 < L) (h : Keys n D A F p q K) :
    ∃ R N g, Table p q A F K L R N g := by
  let S := ∑ i, P.p i
  have cap (i : I) : P.p i ≤ S :=
    Finset.single_le_sum (f:=P.p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have ps := (P.prime 0).pos.trans_le (cap 0)
  let H0 := 3*price p q K L*S*(↑(p*q:ℕ):ℤ)^5
  let H := H0.natAbs+2*S^2+1
  have big : H0 < (H:ℤ) := by unfold H; omega
  have ph : 1 ≤ (H:ℤ) := by unfold H; omega
  obtain ⟨C,J0,b⟩ := Budget.exists s D A (K.natAbs*L.natAbs)
  obtain ⟨J,m,u⟩ := uniform P b.nonneg cap (H:=H) (by unfold H; omega)
  obtain ⟨N,g,w⟩ := records f pr pk pl h cp b u pa qa
  refine ⟨(J:ℤ)^3+(S:ℤ),N,g,by positivity,?_,?_,?_⟩
  · intro X mx nx v fv av
    have r := w X mx nx v fv
    exact (r.ends.bound (r.nz av)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Int.natCast_nonneg S)) (abs_nonneg _))
  · intro X mx nx v fv
    have e := (w X mx nx v fv).ends.small
    apply (le_trans (le_mul_of_one_le_left (abs_nonneg _) ph) e).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  · intro B X Y sx sy mx my nx ny a b c fa fb fc i j k hi hj hk eq
    have fr := smooth_free pa qa sx.smooth
    exact (w X mx nx a fa).equal (w X mx nx b fb) (w Y my ny c fc) f s cp
      (smooth_pos pr mx) (smooth_pos pr my) sx sy fr u.pj (u.prime B fr) big hi hj hk eq

theorem conflict (f : Row n F) (s : RootBarrier.Slow 1 3 F)
    (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (pa : Free P p) (qa : Free P q) (pr : Primes p q)
    (pk : 0 < K) (h : Keys n D A F p q K) : False := by
  obtain ⟨C,L,pc,cl,lp,lq,rate⟩ := widths p q pk
  obtain ⟨_,_,_,t⟩ := make f s cp pa qa pr pk (pc.trans cl) h
  exact t.impossible f pr pk pc cl lp lq rate (h.restrict pr f s (P.prime 0) (cp 0))

#print axioms make
#print axioms conflict

end
end Tunnel

end ThreeCubesResearch.QC
