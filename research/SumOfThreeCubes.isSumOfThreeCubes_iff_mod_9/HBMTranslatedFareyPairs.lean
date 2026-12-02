import HBMTranslatedDyadic
import Mathlib.Data.Int.ModEq

/-! The two-coordinate counting step in the three-dimensional large sieve,
Heath-Brown (2001), Lemma 13.1. Off the anchor rational, at most 6T distinct
denominator/numerator pairs have determinant of absolute value at most T. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedFareyPairs
open Finset HBMTranslatedDyadic

def det (r a q b : ℕ) : ℤ := (q:ℤ)*a-(r:ℤ)*b

private theorem axis_card (T : ℕ) : (axis T).card≤2*T := by
  unfold axis
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  simp [two_mul]

theorem pairs (r a : ℕ) (rp : 0<r) (T : ℕ) (pairs : Finset (ℕ×ℕ))
    (good : ∀ w∈pairs,w.1≤2*r ∧ det r a w.1 w.2≠0 ∧ (det r a w.1 w.2).natAbs≤T) :
    pairs.card≤6*T := by
  let d := Nat.gcd r a
  let h := r/d
  have dr : d∣r := Nat.gcd_dvd_left ..
  have da : d∣a := Nat.gcd_dvd_right ..
  have dp : 0<d := Nat.gcd_pos_of_pos_left _ rp
  have hp : 0<h := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dr) rp
  have eqr : r=d*h := (Nat.mul_div_cancel' dr).symm
  let key (w : ℕ×ℕ) : ℤ := det r a w.1 w.2/(d:ℤ)
  have div (w : ℕ×ℕ) : (d:ℤ)∣det r a w.1 w.2 := dvd_sub
    (dvd_mul_of_dvd_right (by exact_mod_cast da) _) (dvd_mul_of_dvd_left (by exact_mod_cast dr) _)
  have recover (w : ℕ×ℕ) : (d:ℤ)*key w=det r a w.1 w.2 := Int.mul_ediv_cancel' (div w)
  let tag (w : ℕ×ℕ) := (key w,w.1/h)
  have inside {w : ℕ×ℕ} (hw : w∈pairs) : tag w∈axis (T/d) ×ˢ range (2*d+1) := by
    have hw' := good w hw
    have e := recover w
    have mag := congrArg Int.natAbs e
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at mag
    apply mem_product.2
    refine ⟨(axis_iff _).2 ⟨fun z => hw'.2.1 (by change key w=0 at z;rwa [z,mul_zero,eq_comm] at e),?_⟩,?_⟩
    · apply (Nat.le_div_iff_mul_le dp).2
      simpa [Nat.mul_comm] using mag.le.trans hw'.2.2
    · apply mem_range.2
      apply (Nat.div_lt_iff_lt_mul hp).2
      have e' : 2*r=2*d*h := by rw [eqr];ring
      rw [e'] at hw'
      nlinarith [hw'.1]
  have inject : Set.InjOn tag (pairs:Set (ℕ×ℕ)) := by
    intro w hw z hz eq
    have ke : key w=key z := congrArg Prod.fst eq
    have qe : w.1/h=z.1/h := congrArg Prod.snd eq
    have de : det r a w.1 w.2=det r a z.1 z.2 :=
      (recover w).symm.trans ((congrArg (fun v : ℤ => (d:ℤ)*v) ke).trans (recover z))
    have mod0 : (w.1:ℤ)*a ≡ (z.1:ℤ)*a [ZMOD (r:ℤ)] := by
      apply Int.modEq_iff_dvd.2
      use (z.2:ℤ)-w.2
      dsimp only [det] at de
      linear_combination -de
    have red := Int.ModEq.cancel_right_div_gcd (by exact_mod_cast rp : (0:ℤ)<r) mod0
    have qr : w.1%h=z.1%h := by
      change w.1 ≡ z.1 [MOD h]
      have hcast : (w.1:ℤ) ≡ (z.1:ℤ) [ZMOD (h:ℤ)] := by
        simpa only [Int.gcd_natCast_natCast,Int.natCast_ediv,h,d] using red
      exact_mod_cast hcast
    have qeq : w.1=z.1 := by
      calc
        _ = h*(w.1/h)+w.1%h := (Nat.div_add_mod ..).symm
        _ = h*(z.1/h)+z.1%h := by rw [qe,qr]
        _ = _ := Nat.div_add_mod ..
    apply Prod.ext qeq
    dsimp only [det] at de
    rw [qeq] at de
    have rn : (r:ℤ)≠0 := by exact_mod_cast rp.ne'
    exact_mod_cast mul_left_cancel₀ rn (sub_right_inj.1 de)
  apply (card_le_card_of_injOn tag (fun _ hw => inside hw) inject).trans
  rw [card_product,card_range]
  have bound := Nat.mul_le_mul (axis_card (T/d)) (show 2*d+1≤3*d by omega)
  apply bound.trans
  have floor := Nat.div_mul_le_self T d
  nlinarith
#print axioms pairs
end ThreeCubesResearch.HBMTranslatedFareyPairs
