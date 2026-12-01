import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-! Extract all residue-class sums from the digits of one nonnegative integer.
The bound on total mass ensures neither a digit carry nor a wraparound. -/
namespace GoldbachFinite
open Finset

def packedValue (B : ℕ) (s : Finset ℕ) (f g : ℕ→ℕ) :=
  ∑ i ∈ s, f i * B^(g i)

def getBucket (B T d a : ℕ) := ((T % (B^d-1)) % B^(a+1)) / B^a

private lemma digits_bound {B k : ℕ} (hB : 0<B) {s : Finset ℕ} {f g : ℕ→ℕ}
    (hg : ∀ i ∈ s, g i ≤ k) :
    packedValue B s f g ≤ (∑ i ∈ s, f i)*B^k := by
  unfold packedValue
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (hg i hi))

private lemma digits_lt {B k : ℕ} (hB : 0<B) {s : Finset ℕ} {f g : ℕ→ℕ}
    (hg : ∀ i ∈ s, g i < k) (ht : (∑ i ∈ s, f i)<B) :
    packedValue B s f g < B^k := by
  cases k with
  | zero =>
    have h : s=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by have := hg i hi; omega)
    simp [h,packedValue]
  | succ k =>
    calc
      _ ≤ (∑ i ∈ s, f i)*B^k := digits_bound hB (fun i hi => Nat.le_of_lt_succ (hg i hi))
      _ < B*B^k := Nat.mul_lt_mul_of_pos_right ht (Nat.pow_pos hB)
      _ = _ := by rw [pow_succ']

lemma truncate_digits {B : ℕ} (hB : 0<B) (s : Finset ℕ) (f g : ℕ→ℕ)
    (ht : (∑ i ∈ s, f i)<B) (k : ℕ) :
    packedValue B s f g % B^k = packedValue B (s.filter (fun i => g i<k)) f g := by
  let t := s.filter (fun i => g i<k)
  have htt : (∑ i ∈ t, f i) < B := (sum_le_sum_of_subset (filter_subset _ _)).trans_lt ht
  have hsmall := digits_lt (f := f) hB (fun i (hi : i∈t) => (mem_filter.mp hi).2) htt
  have hc : packedValue B s f g ≡ packedValue B t f g [MOD B^k] := by
    dsimp [packedValue,t]
    rw [sum_filter]
    apply Nat.ModEq.sum
    intro i hi
    by_cases h : g i<k
    · simp only [h,if_true]; rfl
    · simp only [h,if_false]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow B (by omega : k≤g i)) _)
  exact Eq.trans hc (Nat.mod_eq_of_lt hsmall)

theorem get_bucket_sum {B d a : ℕ} (hB : 1<B) (hd : 0<d) (ha : a<d)
    (s : Finset ℕ) (f : ℕ→ℕ) (ht : (∑ i ∈ s, f i)+1 < B) :
    getBucket B (packedValue B s f id) d a = ∑ i ∈ s.filter (fun i => i%d=a), f i := by
  let g := fun i => i%d
  have hB0 : 0<B := by omega
  have hmod : B^d ≡ 1 [MOD B^d-1] :=
    ((Nat.modEq_iff_dvd' (Nat.pow_pos hB0)).mpr (dvd_refl _)).symm
  have hc : packedValue B s f id ≡ packedValue B s f g [MOD B^d-1] := by
    apply Nat.ModEq.sum
    intro i hi
    apply Nat.ModEq.mul_left
    change B^i ≡ B^(i%d) [MOD B^d-1]
    calc
      _ = B^(i%d)*(B^d)^(i/d) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ B^(i%d)*1^(i/d) [MOD B^d-1] := Nat.ModEq.mul_left _ (hmod.pow _)
      _ = _ := by simp
  have hgt : packedValue B s f g < B^d-1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have hb := digits_bound (f := f) hB0 (fun i (_ : i∈s) => Nat.le_of_lt_succ (Nat.mod_lt i hd))
    have hp := Nat.pow_pos (n := k) hB0
    have hm := Nat.mul_lt_mul_of_pos_right ht hp
    rw [pow_succ']
    change packedValue B s f (fun i => i%(k+1)) < _
    rw [add_mul,one_mul] at hm
    change packedValue B s f (fun i => i%(k+1)) ≤ _ at hb
    omega
  have hwrap : packedValue B s f id % (B^d-1) = packedValue B s f g :=
    Eq.trans hc (Nat.mod_eq_of_lt hgt)
  have h0 : (∑ i ∈ s, f i)<B := by omega
  let lo := s.filter (fun i => g i<a)
  let mid := s.filter (fun i => g i=a)
  have hsplit : packedValue B (s.filter (fun i => g i<a+1)) f g =
      packedValue B lo f g + (∑ i ∈ mid, f i)*B^a := by
    dsimp [packedValue,lo,mid]
    rw [sum_mul,sum_filter,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases hl : g i<a
    · simp [hl, Nat.lt_succ_of_lt hl, Nat.ne_of_lt hl]
    · by_cases hm : g i=a
      · simp [hm]
      · have hh : ¬g i<a+1 := by omega
        simp [hl,hm,hh]
  have hlo : packedValue B lo f g < B^a :=
    digits_lt hB0 (fun i (hi : i∈lo) => (mem_filter.mp hi).2)
      ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt h0)
  unfold getBucket
  rw [hwrap,truncate_digits hB0 s f g h0,hsplit,Nat.add_mul_div_right _ _ (Nat.pow_pos hB0),
    Nat.div_eq_of_lt hlo,zero_add]

end GoldbachFinite
