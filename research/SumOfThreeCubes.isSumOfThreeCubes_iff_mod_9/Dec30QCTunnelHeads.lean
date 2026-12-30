import Dec30QCTunnelCharge

/-! Three independent divisors give a cubic lower bound and a common divisor across scales. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

open Rotor
attribute [local instance] Rotor.threeSize

variable {P : Base} {J H S m : ℕ} {r s t : ℤ}


structure Heads (P : Base) (S H J X : ℕ) (r : ℤ) : Prop where
  small : (H:ℤ)*|r| ≤ (S:ℤ)*X^5
  factors : ∀ i, ∃ k : ℕ, Pad (P.p i) X J k ∧ ((↑(J*P.p i^k:ℕ):ℤ) ∣ r)

theorem Heads.bound (h : Heads P S H J X r) (nz : r ≠ 0) :
    (X:ℤ)^3 ≤ (J:ℤ)^3*|r| := by
  choose v hv d using h.factors
  have l : X^3 ≤ J^3*P.prod v := by
    have e : (∏ _ : I, X) ≤ ∏ i : I, J*P.p i^v i :=
      Finset.prod_le_prod' fun i _ => (hv i).high
    have card : Fintype.card I = 3 := Fintype.card_fin 3
    simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      card,Base.prod] using e
  have dv : (P.prod v:ℤ) ∣ r := by
    apply P.prod_dvd_int
    intro i
    have dd := d i
    rw [Nat.cast_mul,Nat.cast_pow] at dd
    exact (dvd_mul_left _ _).trans dd
  have a := Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs _ _).mpr dv)
  exact le_trans (by exact_mod_cast l : (X:ℤ)^3 ≤ (J:ℤ)^3*P.prod v)
    (mul_le_mul_of_nonneg_left a (by positivity))

theorem Heads.common (h : Heads P S H J X r) (d : B ≤ X)
    {k : ℕ} (e : Pad (P.p 0) B J k) :
    (↑(J*P.p 0^k:ℕ):ℤ) ∣ r := by
  obtain ⟨l,hl,hd⟩ := h.factors 0
  have v := e.le (d.trans hl.high)
  exact (Int.ofNat_dvd.mpr (Nat.mul_dvd_mul_left J (Nat.pow_dvd_pow _ v))).trans hd

theorem Heads.divisor (h : Heads P S H J X r) (g : Heads P S H J X s)
    (l : Heads P S H J Y t) (d : B ≤ X) (e : B ≤ Y) (fr : Free P B)
    (pj : 0 < J) (cop : B.Coprime J) :
    ∃ G : ℕ, B ≤ G ∧ B.Coprime G ∧ (G:ℤ) ∣ r ∧ (G:ℤ) ∣ s ∧ (G:ℤ) ∣ t := by
  obtain ⟨k,pad⟩ := Pad.exists (P.prime 0).one_lt pj B
  exact ⟨_,pad.high,cop.mul_right ((fr 0).symm.pow_right _),
    h.common d pad,g.common d pad,l.common e pad⟩

#print axioms Heads.bound
#print axioms Heads.divisor

end
end Tunnel

end ThreeCubesResearch.QC
