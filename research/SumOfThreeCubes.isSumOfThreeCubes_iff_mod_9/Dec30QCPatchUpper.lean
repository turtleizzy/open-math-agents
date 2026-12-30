import Dec30QCPatchRadius

/-! Uniform upper count of small residues in a long interval. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Finset
variable {Z X s i j k n d N r g q p a b M H : ℕ} {x y : ℝ} {c t u : ℤ}

theorem Mesh.separate (m : Mesh x Z k c) (h : i/k=j/k)
    (e : i*c - (k:ℤ)*t=j*c-(k:ℤ)*u) : i=j := by
  have pk := (Nat.zero_le _).trans_lt m.low
  have d : (k:ℤ) ∣ (i:ℤ)-j := by
    apply m.inv.symm.dvd_of_dvd_mul_right
    exact ⟨t-u,by linear_combination e⟩
  have r : i%k=j%k := by
    have g := (Int.modEq_iff_dvd.mpr d).symm
    change ((i:ℤ) % k) = ((j:ℤ) % k) at g
    exact_mod_cast g
  have a := Nat.mod_add_div i k
  rw [h,r,Nat.mod_add_div] at a
  exact a.symm

theorem Mesh.count (m : Mesh x Z k c) (z : 2 ≤ Z) (nlow : k ≤ N)
    (hi : N ≤ Z^95) (S : Finset ℕ) (e : ∀ i ∈ S, i ≤ N ∧ Hit x Z i) :
    S.card*Z^6 ≤ 10*N := by
  have pk := (Nat.zero_le _).trans_lt m.low
  have pz : 0 < Z := by omega
  have h (i : ℕ) (v : i ∈ S) : ∃ t : ℤ, (Z:ℤ)^6 * |i*c - (k:ℤ)*t| ≤ 2*k :=
    m.near z ((e i v).1.trans hi) (e i v).2
  choose! f hf using h
  let u (i : ℕ) := i*c - (k:ℤ)*f i
  let R := ((2*k/Z^6:ℕ):ℤ)
  let J := range (N/k+1)
  let T := Icc (-R) R
  have hmap : Set.MapsTo (fun i => (i/k,u i)) S (↑(J ×ˢ T : Finset (ℕ × ℤ))) := by
    intro i v
    have d : |u i| ≤ R := by
      unfold R
      rw [Int.natCast_ediv,Int.le_ediv_iff_mul_le (by positivity)]
      rw [mul_comm, Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
      exact hf i v
    change (i/k,u i) ∈ J ×ˢ T
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (e i v).1)),mem_Icc.mpr (abs_le.mp d)⟩
  have h := card_le_card_of_injOn (fun i => (i/k,u i)) hmap (fun i _ j _ w =>
    m.separate (t:=f i) (u:=f j) (congrArg Prod.fst w) (congrArg Prod.snd w))
  have hj : J.card*k ≤ 2*N := by
    unfold J
    rw [card_range,add_mul,one_mul]
    have := Nat.div_mul_le_self N k
    omega
  have ht : T.card*Z^6 ≤ 5*k := by
    unfold T R
    rw [Int.card_Icc]
    have a : (((2*k/Z^6:ℕ):ℤ) + 1 - -((2*k/Z^6:ℕ):ℤ)).toNat =
        2*(2*k/Z^6)+1 := by omega
    rw [a,add_mul,one_mul,mul_assoc]
    have b := Nat.div_mul_le_self (2*k) (Z^6)
    have y := (Nat.pow_le_pow_right pz (by decide : 6 ≤ 22)).trans m.low.le
    omega
  rw [card_product] at h
  apply le_of_mul_le_mul_right _ pk
  calc
    _ ≤ J.card*T.card*Z^6*k := by gcongr
    _ = (J.card*k)*(T.card*Z^6) := by ring
    _ ≤ (2*N)*(5*k) := Nat.mul_le_mul hj ht
    _ = _ := by ring

#print axioms Mesh.count

end
end Patch

end ThreeCubesResearch.QC
