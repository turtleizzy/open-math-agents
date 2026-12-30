import Dec30QCTunnelHeads

/-! Preserving the sharper residue bound while identifying the three endpoints. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

open Rotor
attribute [local instance] Rotor.threeSize

variable {P : Base} {J H S m : ℕ} {r s t : ℤ}


def Sharp (P : Base) (S H J X : ℕ) (w : ℤ) : Prop :=
  ∀ v : V, X ≤ J*P.prod v → J*P.prod v ≤ S*X →
    (X^4).Coprime (J*P.prod v) ∧ Small (X^4) H w (J*P.prod v)

theorem ready (big : 2*S^2 ≤ H) {G : ℕ} (cop : (X^4).Coprime G)
    (h : Small (X^4) H r G) :
    ∃ z, Ready (X^4) (S^2) r z G ∧ (H:ℤ)*|z| ≤ (G:ℤ)*X^4 := by
  obtain ⟨a,d,e⟩ := h
  have s : (2:ℤ)*(↑(S^2:ℕ):ℤ) ≤ H := by exact_mod_cast big
  refine ⟨G*a,⟨cop,d,a,rfl,(mul_le_mul_of_nonneg_right s (abs_nonneg a)).trans_lt e⟩,?_⟩
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),mul_left_comm]
  rw [Nat.cast_pow] at e
  exact mul_le_mul_of_nonneg_left e.le (Int.natCast_nonneg _)

theorem Sharp.ends (f : Sharp P S H J X r) (cap : ∀ i, P.p i ≤ S)
    (big : 2*S^2 ≤ H) (pj : 0 < J) (le : J ≤ X) :
    ∃ t : ℤ, (X:ℤ)^4 ∣ r-t ∧ Heads P S H J X t := by
  have ps := (P.prime 0).pos.trans_le (cap 0)
  have px := pj.trans_le le
  have hi := le.trans (Nat.le_mul_of_pos_left _ ps : X ≤ S*X)
  have n : Narrow P (X^4) S X J r := by
    intro v lo up
    obtain ⟨cop,s⟩ := f v lo up
    obtain ⟨t,h,_⟩ := ready big cop s
    exact ⟨t,h⟩
  obtain ⟨t,v,hv⟩ := n.ends cap px pj hi
  refine ⟨t,by simpa only [Nat.cast_pow] using (hv 0).2.dvd,?_,?_⟩
  · have b := (hv 0).1.cap (cap 0) hi
    have c := f (Pi.single 0 (v 0))
    rw [Base.prod_single] at c
    obtain ⟨cop,s⟩ := c (hv 0).1.high b
    obtain ⟨u,h,e⟩ := ready big cop s
    have one : 1 ≤ S^2 := one_le_pow₀ ps
    have eq : t=u := (hv 0).2.tie h (by decide : 0 < 1) one one rfl
    rw [eq]
    apply e.trans
    rw [show (S:ℤ)*X^5=(S*X:ℤ)*X^4 by ring]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) (by positivity)
  · intro i
    obtain ⟨a,e,_⟩ := (hv i).2.rep
    exact ⟨v i,(hv i).1,a,e⟩

#print axioms Sharp.ends

end
end Tunnel

end ThreeCubesResearch.QC
