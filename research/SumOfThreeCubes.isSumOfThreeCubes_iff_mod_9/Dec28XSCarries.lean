import Dec28XSMultiplicity
import Dec28XSExchange

/-! An isolated nonzero coefficient in a bounded dyadic expansion survives carries. -/
namespace ThreeCubesResearch.XS.Sparse
open Finset

variable {ι : Type*} {S : Set ℕ} {C D m : ℕ}

def digit (A : Finset ι) (c : ι → ℤ) (P : ι → Finset (List ℕ)) (t : ℕ) : ℤ :=
  ∑ i ∈ A, c i * ↑((P i).filter (fun l => l.sum=t)).card

def expansion (A : Finset ι) (c : ι → ℤ) (P : ι → Finset (List ℕ)) : ℤ :=
  ∑ i ∈ A, c i * ∑ l ∈ P i, (2:ℤ)^l.sum

theorem truncate_one (J : ℕ) (l : List ℕ) :
    (2:ℤ)^J ∣ (2:ℤ)^l.sum - ∑ t ∈ range J, (if l.sum=t then (1:ℤ) else 0)*2^t := by
  by_cases h : l.sum<J
  · rw [sum_eq_single_of_mem l.sum (mem_range.mpr h)]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
  · rw [sum_eq_zero]
    · rw [sub_zero]
      exact pow_dvd_pow _ (by omega)
    · intro t ht
      rw [mem_range] at ht
      simp [show l.sum ≠ t by omega]

theorem truncate_expansion (A : Finset ι) (c : ι → ℤ) (P : ι → Finset (List ℕ)) (J : ℕ) :
    (2:ℤ)^J ∣ expansion A c P - ∑ t ∈ range J, digit A c P t * 2^t := by
  unfold expansion digit
  simp only [sum_mul]
  rw [sum_comm,←sum_sub_distrib]
  apply dvd_sum
  intro i _
  have p := dvd_mul_of_dvd_right
    (dvd_sum (s:=P i) (fun l _ => truncate_one J l)) (c i)
  rw [sum_sub_distrib,sum_comm,mul_sub] at p
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum,sum_mul,mul_assoc]
  simpa only [mul_sum,mul_assoc] using p

theorem Gap.digit_bound (g : Gap S C) (A : Finset ι) (c : ι → ℤ)
    (P : ι → Finset (List ℕ)) (d : ι → ℕ)
    (h : ∀ i ∈ A, ∀ l ∈ P i, Over S l ∧ l.length=d i) (t : ℕ) :
    |digit A c P t| ≤ ∑ i ∈ A, |c i| * (cost C (d i):ℤ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i im
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast g.multiplicity _ (h i im) t)
    (abs_nonneg _)

theorem left_bound (f : ℕ → ℤ) (hf : ∀ t, |f t| < 2^D) (m : ℕ) :
    |∑ t ∈ range (m-D), f t * 2^t| < (2:ℤ)^m := by
  by_cases h : m≤D
  · rw [Nat.sub_eq_zero_of_le h,range_zero,sum_empty,abs_zero]; positivity
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  have bound : ∑ t ∈ range (m-D), |f t*2^t| ≤ 2^D * ∑ t ∈ range (m-D), (2:ℤ)^t := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤2^i)]
    exact mul_le_mul_of_nonneg_right (hf _).le (by positivity)
  apply bound.trans_lt
  have eq : ∑ t ∈ range (m-D), (2:ℤ)^t = 2^(m-D)-1 := by
    simpa using geom_sum_mul (2:ℤ) (m-D)
  rw [eq,mul_sub,←pow_add, Nat.add_sub_of_le (by omega : D ≤ m),mul_one]
  exact sub_lt_self _ (by positivity)

theorem survive (f : ℕ → ℤ) (hf : ∀ t, |f t| < 2^D)
    (nz : f m ≠ 0) (clear : ∀ t, m-D≤t → t≤m+D → t≠m → f t=0) :
    ¬(2:ℤ)^(m+D+1) ∣ ∑ t ∈ range (m+D+1), f t * 2^t := by
  intro dvd
  rw [←sum_range_add_sum_Ico _ (show m-D≤m+D+1 by omega),
    sum_eq_single_of_mem m (mem_Ico.mpr (by omega : m-D≤m ∧ m<m+D+1))] at dvd
  · let a := ∑ t ∈ range (m-D), f t * 2^t
    have low : (2:ℤ)^m ∣ a := by
      have p := (pow_dvd_pow (2:ℤ) (show m≤m+D+1 by omega)).trans dvd
      simpa [a] using dvd_sub p (dvd_mul_left ((2:ℤ)^m) (f m))
    have e : a=0 := Exchange.divisibility low (left_bound f hf m)
    change (2:ℤ)^(m+D+1) ∣ a+f m*2^m at dvd
    rw [e,zero_add,show m+D+1=(D+1)+m by omega,pow_add] at dvd
    have high := (mul_dvd_mul_iff_right (by positivity : (2:ℤ)^m ≠ 0)).mp dvd
    exact nz (Exchange.divisibility ((pow_dvd_pow _ (Nat.le_succ D)).trans high) (hf _))
  · intro t ht tm
    rw [mem_Ico] at ht
    rw [clear t ht.1 (by omega) tm,zero_mul]

#print axioms survive
#print axioms truncate_expansion
end ThreeCubesResearch.XS.Sparse
