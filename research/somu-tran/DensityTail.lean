import DensityPractical
import FormalConjecturesForMathlib.NumberTheory.PolygonalNumber

namespace SomuTran.Density

private lemma base_pos (s i : ℕ) : 0 < base s i := by unfold base; split <;> positivity

private lemma base_monotone (s : ℕ) : Monotone (base s) := by
  intro i j hij
  unfold base
  split <;> gcongr <;> simp_all

private lemma base_next (s i : ℕ) : base s (i+1) ≤ 3*base s i := by
  unfold base
  split <;> rw [pow_succ] <;> ring_nf <;> omega

private lemma base_unbounded (s k : ℕ) : k ≤ base s k := by
  have h : k ≤ 2^k := by induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; have := pow_pos (by decide : 0 < 2) k; omega
  apply h.trans
  unfold base
  split
  · have hle := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
    omega
  · rfl

/-- Once every chosen prime fits in the initial base, a divisor-ratio bound and a
single size inequality suffice at every larger integer. The constant 18 accounts for
the square of the largest base ratio, which is three. -/
theorem practical_tail_from_scale {s n i : ℕ} (hs : 4 ≤ s) (h0 : s%12 ≠ 0) (h4 : s%12 ≠ 4)
    (Q : Finset ℕ) (hq : ∀ p ∈ Q, Good s n p ∧ p ≤ base s i)
    (hlo : 2*s*(base s i * ∏ p ∈ Q,p)^2 < n)
    (hmass : 18*s*(∏ p ∈ Q,p) ≤ ∏ p ∈ Q,(p+1)) :
    2^Q.card ≤ (practicalIndices s n).card := by
  classical
  let q := ∏ p ∈ Q,p
  let M (j : ℕ) := base s j*q
  have hqpos : 0 < q := Finset.prod_pos fun p hp => (hq p hp).1.1.pos
  have hm (j) : 0 < M j := Nat.mul_pos (base_pos s j) hqpos
  have hcover : ∃ v : ℕ, n ≤ 2*s*(M (i+v))^2 := by
    use n
    have hb : n ≤ base s (i+n) :=
      (base_unbounded s n).trans (base_monotone s (by omega))
    have hM : n ≤ M (i+n) := hb.trans (Nat.le_mul_of_pos_right _ hqpos)
    have hsquare := Nat.le_mul_of_pos_right (M (i+n)) (hm (i+n))
    have hscale := Nat.le_mul_of_pos_left ((M (i+n))^2) (by omega : 0 < 2*s)
    nlinarith
  let v := Nat.find hcover
  have htop : n ≤ 2*s*(M (i+v))^2 := Nat.find_spec hcover
  have hv0 : v ≠ 0 := by
    intro he
    rw [he,Nat.add_zero] at htop
    exact (Nat.not_le_of_lt hlo) htop
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hv0
  have hlt : k < Nat.find hcover := by change k < v; omega
  have hbot := Nat.lt_of_not_ge (Nat.find_min hcover hlt)
  have hnext : M (i+v) ≤ 3*M (i+k) := by
    rw [hk,show i+(k+1)=(i+k)+1 by omega]
    exact (Nat.mul_le_mul_right q (base_next s (i+k))).trans_eq (by dsimp [M];ring)
  have hscale : n ≤ 18*s*(M (i+k))^2 := by
    apply htop.trans
    calc
      _ ≤ 2*s*(3*M (i+k))^2 := by gcongr
      _ = _ := by ring
  apply practical_multiplicity hs h0 h4 (i+k) Q (fun p hp =>
    ⟨(hq p hp).1,(hq p hp).2.trans (base_monotone s (by omega))⟩) hbot
  apply hscale.trans
  calc
    _ = (base s (i+k)*q) * (base s (i+k) * (18*s*q)) := by dsimp [M]; ring
    _ ≤ _ := by gcongr

/-- Table-free deterministic form of the construction in the density theorem. The inputs
are an upper bound for the good primes, their product, and the product of one plus each prime. -/
theorem practical_tail {s n y : ℕ} (hs : 4 ≤ s) (h0 : s%12 ≠ 0) (h4 : s%12 ≠ 4)
    (hy : 1 ≤ y) (Q : Finset ℕ) (hq : ∀ p ∈ Q, Good s n p ∧ p ≤ y)
    (hlo : 2*s*(3*y*∏ p ∈ Q,p)^2 < n)
    (hmass : 18*s*(∏ p ∈ Q,p) ≤ ∏ p ∈ Q,(p+1)) :
    2^Q.card ≤ (practicalIndices s n).card := by
  classical
  have ex : ∃ i : ℕ, y ≤ base s i := ⟨y,base_unbounded s y⟩
  let i := Nat.find ex
  have hi : y ≤ base s i := Nat.find_spec ex
  have hupper : base s i ≤ 3*y := by
    by_cases he : i=0
    · rw [he,base]
      split <;> simp <;> omega
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he
      have hlt : k < Nat.find ex := by change k < i; omega
      have hsmall := Nat.lt_of_not_ge (Nat.find_min ex hlt)
      rw [hk]
      exact (base_next s k).trans (Nat.mul_le_mul_left 3 hsmall.le)
  apply practical_tail_from_scale hs h0 h4 Q (fun p hp => ⟨(hq p hp).1,(hq p hp).2.trans hi⟩) _ hmass
  apply lt_of_le_of_lt _ hlo
  gcongr

/-- Equality with the ordinary polygonal sequence in Formal Conjectures. -/
theorem ordinary_eq_polygonalNumber {s : ℕ} (hs : 4 ≤ s) (k : ℕ) :
    ordinary s k=Nat.polygonalNumber s k := by
  cases k with
  | zero => simp [ordinary]
  | succ k =>
    have hA : (s-2)*(k+1)-(s-4)=(s-2)*k+2 := by rw [Nat.mul_succ]; omega
    unfold ordinary Nat.polygonalNumber
    rw [hA, Nat.add_one_sub_one,
      show (k+1)*((s-2)*k+2)=(s-2)*(k+1)*k+(k+1)*2 by ring,
      Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

/-- The deterministic conclusion in the source library's definitions, with each distinct
index witnessing an actual equality and a positive practical summand. -/
theorem positive_practical_representations {s n y : ℕ} (hs : 4 ≤ s)
    (h0 : s%12 ≠ 0) (h4 : s%12 ≠ 4) (hy : 1 ≤ y) (Q : Finset ℕ)
    (hq : ∀ p ∈ Q, Good s n p ∧ p ≤ y)
    (hlo : 2*s*(3*y*∏ p ∈ Q,p)^2 < n)
    (hmass : 18*s*(∏ p ∈ Q,p) ≤ ∏ p ∈ Q,(p+1)) :
    ∃ K : Finset ℕ, 2^Q.card ≤ K.card ∧
      ∀ k ∈ K, ∃ p : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n=p+Nat.polygonalNumber s k := by
  refine ⟨practicalIndices s n,practical_tail hs h0 h4 hy Q hq hlo hmass,?_⟩
  classical
  intro k hk
  have hmem : 0 < n-ordinary s k ∧ Nat.IsPractical (n-ordinary s k) :=
    (Finset.mem_filter.mp hk).2
  exact ⟨n-ordinary s k,hmem.1,hmem.2,by rw [← ordinary_eq_polygonalNumber hs]; omega⟩

end SomuTran.Density

#print axioms SomuTran.Density.practical_tail

#print axioms SomuTran.Density.positive_practical_representations
