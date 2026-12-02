import DegreeFiveSparseCertificate

/-! Check products one residue class at a time using precomputed coefficient lists. -/
namespace ThreeCubesResearch.DegreeFiveBucketCertificate

open DegreeFiveSparseCertificate

def bucket (m i : ℕ) (q : Sparse) : Sparse := q.filter fun t => t.1%m=i

def complement (m j k : ℕ) := (j+(m-k%m))%m

private theorem complement_iff {m j : ℕ} (hm : 0<m) (hj : j<m) (k l : ℕ) :
    (k+l)%m=j ↔ l%m=complement m j k := by
  let r := k%m
  have hr : r ≤ m := (Nat.mod_lt _ hm).le
  have kr : k ≡ r [MOD m] := (Nat.mod_modEq k m).symm
  have kinv : k+(m-r) ≡ 0 [MOD m] := by
    simpa [Nat.add_sub_of_le hr] using
      (kr.add_right (m-r)).trans (show r+(m-r) ≡ 0 [MOD m] by
        rw [Nat.add_sub_of_le hr]; exact Nat.modulus_modEq_zero)
  have round : k+(j+(m-r)) ≡ j [MOD m] := by
    simpa [add_comm,add_left_comm,add_assoc] using kinv.add_left j
  change (k+l)%m=j ↔ l%m=(j+(m-r))%m
  rw [← Nat.mod_eq_of_lt hj]
  change k+l ≡ j [MOD m] ↔ l ≡ (j%m+(m-r)) [MOD m]
  rw [Nat.mod_eq_of_lt hj]
  exact ⟨fun h => Nat.ModEq.add_left_cancel' k (h.trans round.symm),
    fun h => (h.add_left k).trans round⟩

private theorem row_bucket {m j : ℕ} (hm : 0<m) (hj : j<m) (s : ℕ×ℤ) (q : Sparse) :
    row s (bucket m (complement m j s.1) q) = slicedRow m j s q := by
  induction q with
  | nil => rfl
  | cons t q ih =>
    obtain ⟨l,c⟩ := t
    by_cases h : (s.1+l)%m=j
    · have yes := (complement_iff hm hj s.1 l).mp h
      simpa [row,bucket,slicedRow,h,yes] using ih
    · have no := mt (complement_iff hm hj s.1 l).mpr h
      simpa [row,bucket,slicedRow,h,no] using ih

structure Cached where
  scalar : ℤ
  left : Sparse
  right : Sparse
  table : Array Sparse

def original (t : Cached) : Product := (t.scalar,t.left,t.right)

def valid (m : ℕ) (t : Cached) : Bool :=
  (List.range m).all fun i => t.table[i]?.getD [] == bucket m i t.right

def cachedMultiply (m j : ℕ) (table : Array Sparse) : Sparse → Sparse
  | [] => []
  | s::p => merge (row s (table[complement m j s.1]?.getD [])) (cachedMultiply m j table p)

def cachedSum (m j : ℕ) : List Cached → Sparse
  | [] => []
  | t::r => merge (scale t.scalar (cachedMultiply m j t.table t.left)) (cachedSum m j r)

private theorem mult_eq {m j : ℕ} (hm : 0<m) (hj : j<m) (t : Cached) (h : valid m t)
    (p : Sparse) : cachedMultiply m j t.table p = slicedMultiply m j p t.right := by
  have good (i : ℕ) (hi : i<m) : t.table[i]?.getD [] = bucket m i t.right := by
    exact beq_iff_eq.mp ((List.all_eq_true.mp h) _ (List.mem_range.mpr hi))
  induction p with
  | nil => rfl
  | cons s p ih =>
    have bound : complement m j s.1 < m := Nat.mod_lt _ hm
    rw [cachedMultiply,slicedMultiply,ih,good _ bound,row_bucket hm hj]

theorem sum_eq {m j : ℕ} (hm : 0<m) (hj : j<m) (ts : List Cached)
    (h : ts.all (valid m)) : cachedSum m j ts = slicedSum m j (ts.map original) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [cachedSum,List.map_cons,slicedSum,original,mult_eq hm hj t h.1,ih h.2]

theorem zero_of_cached {m : ℕ} (hm : 0<m) (a v w z : ℚ) (ts : List Cached)
    (safe : (ts.map original).all fun t => (t.2.1.all fun x => admissible x.1) &&
      (t.2.2.all fun x => admissible x.1))
    (tables : ts.all (valid m)) (empty : ∀ j : Fin m, (cachedSum m j.val ts).isEmpty) :
    value a v w z (ts.map original) = 0 :=
  zero_of_slices hm _ _ _ _ _ safe (fun j => (sum_eq hm j.isLt ts tables) ▸ empty j)

#print axioms zero_of_cached
end ThreeCubesResearch.DegreeFiveBucketCertificate
