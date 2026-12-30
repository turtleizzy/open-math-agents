import Dec30LBRays

/-! Maximizing the matching depth over a finite support. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

theorem excludes_all (f : Profile M P) (h : 0 < N) (e : N.Coprime M) (sp : 0 < s) (a : active P s) :
    ∃ k : ℕ, ∀ W, indivisible W → along P (s^k) W →
      ∀ p : ℕ, p.Prime → p ∣ N → ∃ j : ℕ, ¬ along P (p^j) W := by
  choose! l b using fun p (g : p.Prime) (z : p ∣ N) =>
    excludes f g (e.of_dvd_left z) a
  refine ⟨∑ p ∈ N.primeFactors, l p, fun W i r p u v => ?_⟩
  have j := Nat.mem_primeFactors.mpr ⟨u,v,h.ne'⟩
  exact b p u v W i (along.descend f r (Nat.pow_dvd_pow _
    (single_le_sum (f:=l) (fun _ _ => Nat.zero_le _) j)) (pow_pos sp _))

theorem limited (f : Profile M P) (h : 0 < N)
    (e : ∀ p : ℕ, p.Prime → p ∣ N → ∃ j : ℕ, ¬ along P (p^j) W) :
    ∃ k : ℕ, ∀ q : ℕ, (∃ j : ℕ, q ∣ N^j) → along P q W → q ∣ N^k := by
  choose! y l using e
  let k := ∑ p ∈ N.primeFactors, y p
  refine ⟨k,fun q ⟨j,w⟩ z => ?_⟩
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p i u v
  by_cases ip : i = 0
  · simp [ip]
  have pn := u.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p ip) (v.trans w))
  have d : y p ≤ k := single_le_sum (f:=y) (fun _ _ => Nat.zero_le _)
    (Nat.mem_primeFactors.mpr ⟨u,pn,h.ne'⟩)
  have a : i < y p := by
    by_contra! ge
    exact l p u pn (along.descend f z (dvd_trans (Nat.pow_dvd_pow p ge) v)
      (Nat.pos_of_dvd_of_pos w (pow_pos h j)))
  exact dvd_trans (Nat.pow_dvd_pow p (a.le.trans d)) (pow_dvd_pow_of_dvd pn _)

theorem endpoint (f : Profile M P) (h : 0 < N)
    (e : ∀ p : ℕ, p.Prime → p ∣ N → ∃ j : ℕ, ¬ along P (p^j) W) :
    ∃ d : ℕ, 0 < d ∧ (∃ k : ℕ, d ∣ N^k) ∧ along P d W ∧ Edge P d N W := by
  obtain ⟨k,z⟩ := limited f h e
  let S := (N^k).divisors.filter fun q => along P q W
  have w : 1 ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨one_dvd _,(pow_pos h k).ne'⟩,fun _ _ => by simp⟩
  let d := S.max' ⟨_,w⟩
  have mem : d ∈ S := max'_mem _ _
  have i := (Nat.mem_divisors.mp (mem_filter.mp mem).1).1
  have p := Nat.pos_of_dvd_of_pos i (pow_pos h k)
  refine ⟨d,p,⟨k,i⟩,(mem_filter.mp mem).2,fun r pr rn v => ?_⟩
  have l : d*r ∣ N^(k+1) := by rw [pow_succ]; exact Nat.mul_dvd_mul i rn
  have t : d*r ∈ S := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨z _ ⟨_,l⟩ v,(pow_pos h k).ne'⟩,v⟩
  exact (show d < d*r by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left pr.one_lt p).not_ge (le_max' _ _ t)

#print axioms endpoint

end
end ThreeCubesResearch.LB
