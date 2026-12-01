import TernaryLift
import PolygonalFinite

/-! # A practical number and two octagonal numbers, for every positive integer -/

namespace A374415

def octagonal (k : ℕ) : ℕ := k*(3*k-2)

private theorem oct_cast (k : ℕ) : (octagonal k : ℤ) = oct k := by
  rcases k with _ | k
  · simp [octagonal,oct]
  · unfold octagonal oct; push_cast [Nat.cast_sub (by omega : 2 ≤ 3*(k+1))]; ring

/-- Four finite moduli supplement the ternary lifting argument. -/
theorem short_residues (a n : ℕ) (ha : 4 ≤ a) : ∃ k l : ℕ,
    11*k < 2*(2*3^a) ∧ 11*l < 2*(2*3^a) ∧ octagonal k + octagonal l ≡ n [MOD 2*3^a] := by
  by_cases hlarge : 8 ≤ a
  · obtain ⟨k,l,hk,hl,hks,hls,h⟩ := short_octagonal n a hlarge
    lift k to ℕ using hk; lift l to ℕ using hl
    have hks' : 6*k < 2*3^a := by exact_mod_cast hks
    have hls' : 6*l < 2*3^a := by exact_mod_cast hls
    refine ⟨k,l,by omega,by omega,Int.natCast_modEq_iff.mp ?_⟩
    push_cast; simpa only [oct_cast] using h
  have cert (e K : ℕ) (hsize : 11*(K-1)<2*(2*3^e))
      (hh : PolygonalFinite.residueMask octagonal K (2*3^e)=2^(2*3^e)-1) : ∃ k l : ℕ,
      11*k < 2*(2*3^e) ∧ 11*l < 2*(2*3^e) ∧ octagonal k + octagonal l ≡ n [MOD 2*3^e] := by
    obtain ⟨k,l,hk,hl,hr⟩ := PolygonalFinite.indices_by_mask _ _ _ (by positivity) hh n
    have size (x : ℕ) (hx : x<K) := lt_of_le_of_lt (Nat.mul_le_mul_left 11 (by omega : x ≤ K-1)) hsize
    exact ⟨k,l,size k hk,size l hl,hr⟩
  have h' : a ≤ 7 := by omega
  interval_cases a
  · exact cert 4 30 (by decide) (by decide +kernel)
  · exact cert 5 89 (by decide) (by decide +kernel)
  · exact cert 6 266 (by decide) (by decide +kernel)
  · exact cert 7 796 (by decide) (by decide +kernel)

private theorem scale (n : ℕ) (hn : 5832 < n) : ∃ a ≥ 4,
    2*(2*3^a)^2 < 9*n ∧ n ≤ 2*(2*3^a)^2 := by
  let P := fun a : ℕ => 4 ≤ a ∧ n ≤ 2*(2*3^a)^2
  have hex : ∃ a, P a := by
    refine ⟨n,by omega,?_⟩
    have h2 := Nat.lt_two_pow_self (n := n)
    have h3 := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n
    nlinarith only [h2,h3,Nat.one_le_two_pow (n := n)]
  let a := Nat.find hex
  obtain ⟨ha,ht⟩ := Nat.find_spec hex
  refine ⟨a,ha,?_,ht⟩
  by_cases h : a=4
  · rw [h]; norm_num; omega
  obtain ⟨b,hb⟩ : ∃ b, a=b+1 := ⟨a-1,by omega⟩
  have hnot := Nat.find_min hex (by omega : b<a)
  have hlow : 2*(2*3^b)^2<n := by by_contra! h'; exact hnot ⟨by omega,h'⟩
  rw [hb,pow_succ (3 : ℕ) b]
  nlinarith only [hlow]

private theorem practical_ternary {a t : ℕ} (ha : 1 ≤ a) (ht : 0 < t)
    (hbound : t ≤ 2*(2*3^a)) : Nat.IsPractical ((2*3^a)*t) := by
  apply A373687.practical_mul (by simpa using A373687.practical_two_pow_mul_three_pow (a:=1) (by decide) a) ht
  rw [Nat.Coprime.sum_divisors_mul ((by decide : Nat.Coprime 2 3).pow_right a),
    Nat.sum_divisors_prime_pow Nat.prime_three]
  have hs : (∑ i ∈ Finset.range (a+1), (3 : ℕ)^i)*2+1=3^a*3 := by
    simpa [pow_succ] using geom_sum_mul_add (2:ℕ) (a+1)
  rw [show (∑ d ∈ (2:ℕ).divisors, d) = 3 by decide]
  have hpow : 3 ≤ (3:ℕ)^a := Nat.pow_le_pow_right (by decide : 0<3) ha
  omega

/-- The octagonal case of Somu and Tran's Conjecture 14. -/
theorem all_positive (n : ℕ) (hn : 0<n) : ∃ p k l : ℕ,
    0<p ∧ Nat.IsPractical p ∧ n=p+octagonal k+octagonal l := by
  by_cases hsmall : n ≤ 5832
  · exact PolygonalFinite.range_by_mask octagonal 46 5832 (by decide +kernel) n hn hsmall
  obtain ⟨a,ha,hlo,hhi⟩ := scale n (by omega)
  obtain ⟨k,l,hk,hl,hr⟩ := short_residues a n ha
  let M : ℕ := 2*3^a
  change 2*M^2<9*n at hlo
  change n≤2*M^2 at hhi
  change 11*k<2*M at hk
  change 11*l<2*M at hl
  have hksq := Nat.mul_self_lt_mul_self hk
  have hlsq := Nat.mul_self_lt_mul_self hl
  have upper (x : ℕ) : octagonal x ≤ 3*x^2 := by
    unfold octagonal
    calc x*(3*x-2) ≤ x*(3*x) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
         _ = _ := by ring
  have hlt : octagonal k+octagonal l<n := by nlinarith only [hksq,hlsq,upper k,upper l,hlo]
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hr
  change n - (octagonal k+octagonal l) = M*t at ht
  have heq : n = M*t + octagonal k + octagonal l := by omega
  have ht0 : 0<t := by
    by_contra! h
    rw [show t=0 by omega, mul_zero] at ht
    omega
  have hp : 0<M := by dsimp [M]; positivity
  have hbound : t ≤ 2*M := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [heq,hhi,Nat.zero_le (octagonal k),Nat.zero_le (octagonal l)]
  exact ⟨M*t,k,l,Nat.mul_pos hp ht0,practical_ternary (by omega) ht0 hbound,heq⟩

end A374415
