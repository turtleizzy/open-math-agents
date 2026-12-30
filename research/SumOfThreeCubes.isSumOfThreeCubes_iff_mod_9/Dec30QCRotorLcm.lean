import Dec30QCRotorEnds

/-! Coprimality across the endpoints forces vanishing because six powers outweigh five. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
attribute [local instance] sixSize
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


variable {M Y L r : ℕ} {w u : ℤ}

theorem Ready.bound (h : Ready m M w u r) (hM : 0 < M) : |u| ≤ (r:ℤ)*m := by
  obtain ⟨a,rfl,ha⟩ := h.rep
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (abs_nonneg a)
    (by omega : (1:ℤ) ≤ 2*M)).trans ha.le) (Int.natCast_nonneg _)

theorem Base.prod_large (P : Base) (v : V) (hY : 0 < Y) (_hL : 0 < L)
    (big : L^6*M < Y) (hi : ∀ i, Y ≤ L*P.p i^v i) :
    M*Y*Y^4 < P.prod v := by
  have e : Y^6 ≤ L^6*P.prod v := by
    have h : (∏ _ : I, Y) ≤ ∏ i : I, L*P.p i^v i :=
      Finset.prod_le_prod' fun i _ => hi i
    have card : Fintype.card I = 6 := Fintype.card_fin 6
    simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      card,Base.prod] using h
  apply lt_of_mul_lt_mul_left' (a:=L^6)
  rw [show L^6*(M*Y*Y^4) = (L^6*M)*Y^5 by ring]
  exact ((Nat.mul_lt_mul_of_pos_right big (by positivity : 0 < Y^5)).trans_eq
    (by ring : Y*Y^5 = Y^6)).trans_le e

theorem Narrow.force (h : Narrow P (Y^4) M Y L w) (hM : ∀ i, P.p i ≤ M)
    (hY : 0 < Y) (hL : 0 < L) (big : L^6*M < Y) : (Y:ℤ)^4 ∣ w := by
  have hM0 := (P.prime 0).pos.trans_le (hM 0)
  have cap : L ≤ M*Y :=
    ((Nat.le_self_pow (by decide : 6 ≠ 0) L).trans
      (Nat.le_mul_of_pos_right _ hM0)).trans (big.le.trans (Nat.le_mul_of_pos_left _ hM0))
  obtain ⟨u,v,hv⟩ := h.ends hM hY hL cap
  have d : (P.prod v:ℤ) ∣ u := by
    apply P.prod_dvd_int
    intro i
    obtain ⟨a,e,_⟩ := (hv i).2.rep
    rw [e,Nat.cast_mul,Nat.cast_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have small : |u| < (P.prod v:ℤ) := by
    apply ((hv 0).2.bound (by positivity)).trans_lt
    exact_mod_cast (Nat.mul_le_mul_right (Y^4) ((hv 0).1.cap (hM 0) cap)).trans_lt
      (P.prod_large v hY hL big (fun i => (hv i).1.high))
  have eq : u=0 := by
    by_contra ne
    exact small.not_ge (Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs _ _).mpr d))
  simpa only [eq,sub_zero,Nat.cast_pow] using (hv 0).2.dvd

#print axioms Narrow.force

end
end Rotor

end ThreeCubesResearch.QC
