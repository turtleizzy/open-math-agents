import Dec29FXMeshWalk

/-! A common linear functional on a walk is forced by disjoint pure powers. -/
namespace ThreeCubesResearch.MeshSharp
open Stride MeshContact Finset

variable {T : ℕ → Vec} {S : Finset ℕ} {A v w N U Y : Vec}
  {M B H J L q p : ℕ} {n D g C z K : ℤ}

theorem pure_zero (ps : PrimeSet S n M) (many : 8 ≤ S.card)
    (pb : 0 < B) (ph : 0 < H) (small : |z| < (B : ℤ)^4)
    (div : ∀ p, ∀ hp : p ∈ S, ((p^(atExp (B*H^3) (ps p hp).1) : ℕ) : ℤ) ∣ z) :
    z = 0 := by
  let L : ℕ → ℕ := fun p => if h : p ∈ S then p^atExp (B*H^3) (ps p h).1 else 1
  have large (p : ℕ) (sp : p ∈ S) : B ≤ L p^2 := by
    simp only [L,dif_pos sp]
    exact (Nat.le_mul_of_pos_right B (pow_pos ph _)).trans (atExp.bound _ _)
  have prod : B^4 ≤ ∏ p ∈ S, L p := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [←pow_mul, ← Finset.prod_pow]
    calc
      _ ≤ B^S.card := Nat.pow_le_pow_right pb many
      _ = ∏ _p ∈ S, B := (prod_const _).symm
      _ ≤ _ := prod_le_prod (fun _ _ => Nat.zero_le _) large
  have cop : (S : Set ℕ).Pairwise (Function.onFun IsCoprime (fun p => (L p : ℤ))) := by
    intro p hp q hq ne
    change p ∈ S at hp
    change q ∈ S at hq
    change IsCoprime (L p : ℤ) (L q : ℤ)
    simp only [L,dif_pos hp,dif_pos hq]
    exact (((Nat.coprime_primes (ps p hp).1 (ps q hq).1).mpr ne).pow _ _).isCoprime
  apply zero_of_small_dvd (prod_dvd_of_coprime (z := z) cop
    (fun p hp => by simpa only [L,dif_pos hp] using div p hp))
  rw [← Nat.cast_prod]
  exact small.trans_le (by exact_mod_cast prod)

theorem max_size (A : Vec) : ∃ r : ℤ, ∀ i, |A i| ≤ r := by
  obtain ⟨j,_,big⟩ := (univ : Finset (Fin 3)).exists_max_image
    (fun j => |A j|) univ_nonempty
  exact ⟨_, fun i => big i (mem_univ i)⟩

theorem Short.uniform (s : Short B H n v) :
    ∃ R : ℤ, (∀ i, |v i| ≤ R) ∧ 16*|n|^2*R^2 ≤ (B : ℤ)*H := by
  obtain ⟨j,_,big⟩ := (univ : Finset (Fin 3)).exists_max_image
    (fun j => |v j|) univ_nonempty
  exact ⟨_, fun i => big i (mem_univ i),s j⟩

theorem Short.common (a : Short B H n v) (b : Short B H n w) :
    ∃ R : ℤ, (∀ i, |v i| ≤ R) ∧ (∀ i, |w i| ≤ R) ∧
      16 * |n|^2 * R^2 ≤ (B : ℤ)*H := by
  obtain ⟨s,hv,u⟩ := a.uniform
  obtain ⟨t,hw,w'⟩ := b.uniform
  rcases le_total s t with h | h
  · exact ⟨t,fun i => (hv i).trans h,hw,w'⟩
  · exact ⟨s,hv,fun i => (hw i).trans h,u⟩

theorem endpoint_value (f : Family n (factor n M) T)
    (c : Centre T S n D A) (ps : PrimeSet S n M) (many : 8 ≤ S.card)
    (hn : n ≠ 0) (size : Sized T (factor n M) J)
    (large : J ≤ B) (pb : 0 < B) (ph : 0 < H)
    (ak : ∀ i, |A i| ≤ K)
    (huge : 3*(K + |D| * M^3 * H^2)*H < (B : ℤ))
    (sp : p ∈ S) (tiny : ∀ i, |Y i| ≤ (B : ℤ)*H)
    (kill : ∀ v, Step T S B H M v → dot v Y = 0) :
    dot (A - D • T (B*(p^atExp (B*H^3) (ps p sp).1))) Y = 0 := by
  let L := p^atExp (B*H^3) (ps p sp).1
  let X := T (B*L)
  let W := A - D • X
  have hM := (ps p sp).1.pos.trans_le (ps p sp).2.1
  have epos := Nat.mul_pos pb (pow_pos ph 3)
  have band : Band (B*H^3) M L := atExp.band (ps p sp).1 (ps p sp).2.1 epos
  have wsize (i : Fin 3) : |W i| ≤ (K + |D| * M^3 * H^2) * B^2 := by
    have s : |X i| ≤ (B : ℤ)^2*M^3*H^2 :=
      strip_height hn hM size band large pb ph i
    have hk := (abs_nonneg _).trans (ak i)
    have t : |A i| ≤ K*B^2 := (ak i).trans (le_mul_of_one_le_right hk
      (one_le_pow₀ (show 1 ≤ (B : ℤ) by exact_mod_cast pb)))
    change |A i - D * X i| ≤ _
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add t (mul_le_mul_of_nonneg_left s (abs_nonneg D))).trans_eq (by ring)
  have small : |dot W Y| < (B : ℤ)^4 := by
    apply (dot_bound wsize tiny).trans_lt
    convert mul_lt_mul_of_pos_right huge (show (0 : ℤ)<B^3 by positivity) using 1 <;> ring
  refine pure_zero ps many pb ph small ?_
  intro q sq
  have keep (v) (sv : Step T S B H M v) (x : Vec) (k : ℤ) :
      dot (A-D • (x+k • v)) Y = dot (A-D • x) Y := by
    have d := kill v sv
    simp only [dot,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at *
    linear_combination -D*k*d
  have same := same_endpoint f ps pb ph sp sq (fun x => dot (A-D • x) Y) keep
  change (↑(q ^ atExp (B*H^3) (ps q sq).1) : ℤ) ∣
    dot (A - D • T (B*(p^atExp (B*H^3) (ps p sp).1))) Y
  rw [same]
  let j := atExp (B*H^3) (ps q sq).1
  have pos := Nat.mul_pos pb (pow_pos (ps q sq).1.pos j)
  have h (i : Fin 3) := (c.matchAt q sq).lift f (ps q sq).1 j pos
    (dvd_mul_left _ _) i
  rw [dot_sub,Nat.cast_pow]
  exact dot_change (X := A) (Y := D • T (B*(q^j))) h Y

theorem coordinate_test (i : Fin 3) (W : Vec) :
    dot W (fun k => if k=i then (1:ℤ) else 0) = W i := by
  fin_cases i <;> simp [dot]

theorem cross_test (i : Fin 3) (X Y : Vec) :
    dot X (cross (fun k => if k=i then (1:ℤ) else 0) Y) = cross Y X i := by
  fin_cases i <;> simp [dot,cross] <;> ring

theorem cross_test_bound (i j : Fin 3) (s : ∀ j, |v j| ≤ C) :
    |cross (fun k => if k=i then (1:ℤ) else 0) v j| ≤ C := by
  have nn := (abs_nonneg _).trans (s 0)
  fin_cases i <;> fin_cases j <;> simp [cross,nn,s]

#print axioms pure_zero
#print axioms endpoint_value
#print axioms cross_test_bound

end ThreeCubesResearch.MeshSharp
