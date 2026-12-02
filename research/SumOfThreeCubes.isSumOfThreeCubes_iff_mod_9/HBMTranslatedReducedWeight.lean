import HBMTranslatedDivisorTail
import Mathlib.Data.Finset.NatDivisors

/-! The divisor-weighted frequency multiplicity in Heath-Brown (2001),
immediately following (13.1). The fixed enlargement c of the congruence
modulus in the 2004 translated argument is included. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedReducedWeight
open Finset
open scoped Pointwise

def harmonic (B : ℕ) : ℝ := ∑ n ∈ Icc 1 B,1/(n:ℝ)

theorem harmonic_nonneg (B : ℕ) : 0≤harmonic B := sum_nonneg fun _ _ => by positivity

theorem harmonic_mono {A B : ℕ} (h : A≤B) : harmonic A≤harmonic B :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) fun _ _ _ => by positivity

theorem tau_mul (m n : ℕ) : (m*n).divisors.card ≤ m.divisors.card*n.divisors.card := by
  rw [Nat.divisors_mul,Finset.mul_def]
  exact card_image_le.trans_eq (card_product ..)

private theorem shifted (D B : ℕ) :
    (∑ n ∈ Ioc D B,(n.divisors.card:ℝ)/(n:ℝ)^2) ≤5*(harmonic B+1)/(D+1) := by
  by_cases db : D≤B
  swap
  · rw [Ioc_eq_empty (by omega),sum_empty]
    have := harmonic_nonneg B
    positivity
  by_cases dp : 0<D
  · have dr : (0:ℝ)<D := by exact_mod_cast dp
    apply (HBMTranslatedDivisorTail.divisor_tail dp B).trans
    change (2/(D:ℝ))*(harmonic D+1)≤_
    apply (mul_le_mul_of_nonneg_left (add_le_add (harmonic_mono db) (le_refl 1)) (by positivity : 0≤2/(D:ℝ))).trans
    rw [mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by linarith [harmonic_nonneg B])
    rw [div_le_div_iff₀ dr (by positivity)]
    have : (1:ℝ)≤D := by exact_mod_cast dp
    linarith
  · have dz : D=0 := by omega
    subst D
    by_cases bz : B=0
    · simp [bz,harmonic]
    have bp := Nat.pos_of_ne_zero bz
    have split : Ioc 0 B=insert 1 (Ioc 1 B) := by ext n; simp; omega
    rw [split,sum_insert (by simp)]
    have tail := HBMTranslatedDivisorTail.divisor_tail (D:=1) (by decide) B
    norm_num at tail ⊢
    linarith [harmonic_nonneg B]

theorem reduced_weight {q N : ℕ} (qp : 0<q) (np : 0<N) (B : ℕ) :
    (∑ n ∈ (Ioc N B).filter (fun n => q∣n),(n.divisors.card:ℝ)/(n:ℝ)^2) ≤
      5*(q.divisors.card:ℝ)*(harmonic B+1)/(q*N) := by
  let sub := (Ioc N B).filter fun n => q∣n
  let red (n : ℕ) := n/q
  have eq {n} (hn : n∈sub) : q*red n=n := Nat.mul_div_cancel' (mem_filter.1 hn).2
  have into {n} (hn : n∈sub) : red n∈Ioc (N/q) B := by
    obtain ⟨lo,hi⟩ := mem_Ioc.1 (mem_filter.1 hn).1
    refine mem_Ioc.2 ⟨(Nat.div_lt_iff_lt_mul qp).2 ?_,(Nat.div_le_self ..).trans hi⟩
    rwa [Nat.mul_comm,eq hn]
  have inj : Set.InjOn red (sub:Set ℕ) := fun _ hx _ hy h => (eq hx).symm.trans
    ((congrArg (fun a => q*a) h).trans (eq hy))
  let f (h : ℕ) := (h.divisors.card:ℝ)/(h:ℝ)^2
  let c := (q.divisors.card:ℝ)/(q:ℝ)^2
  have cp : 0≤c := by dsimp [c]; positivity
  have step {n} (hn : n∈sub) : f n≤c*f (red n) := by
    have tr : (n.divisors.card:ℝ)≤(q.divisors.card:ℝ)*(red n).divisors.card := by
      have ht := tau_mul q (red n)
      rw [eq hn] at ht
      exact_mod_cast ht
    have er : (n:ℝ)=(q:ℝ)*red n := by exact_mod_cast (eq hn).symm
    change (n.divisors.card:ℝ)/(n:ℝ)^2≤_
    apply (div_le_div_of_nonneg_right tr (sq_nonneg _)).trans_eq
    rw [er,mul_pow]; dsimp only [c,f]; ring
  calc
    _ ≤ ∑ n ∈ sub,c*f (red n) := sum_le_sum (fun _ hn => step hn)
    _ = c*∑ h ∈ sub.image red,f h := by rw [sum_image inj,mul_sum]
    _ ≤ c*∑ h ∈ Ioc (N/q) B,f h := by
      apply mul_le_mul_of_nonneg_left _ cp
      apply sum_le_sum_of_subset_of_nonneg
      · intro h hh
        obtain ⟨n,hn,rfl⟩ := mem_image.1 hh
        exact into hn
      · intros;dsimp [f];positivity
    _ ≤ c*(5*(harmonic B+1)/((N/q:ℕ)+1)) := mul_le_mul_of_nonneg_left (shifted _ _) cp
    _ ≤ _ := by
      have qr : (0:ℝ)<q := by exact_mod_cast qp
      have nr : (0:ℝ)<N := by exact_mod_cast np
      have h := (Nat.div_lt_iff_lt_mul qp).1 (Nat.lt_succ_self (N/q))
      have hr : (N:ℝ)≤((N/q:ℕ)+1:ℝ)*q := by exact_mod_cast h.le
      dsimp only [c]
      have alg : (q.divisors.card:ℝ)/(q:ℝ)^2*(5*(harmonic B+1)/((N/q:ℕ)+1)) =
          (5*(q.divisors.card:ℝ)*(harmonic B+1))/((q:ℝ)*(((N/q:ℕ)+1:ℝ)*q)) := by
        have : ((N/q:ℕ)+1:ℝ)≠0 := by positivity
        field_simp [qr.ne',this]
      rw [alg]
      apply div_le_div_of_nonneg_left _ (by positivity) (mul_le_mul_of_nonneg_left hr qr.le)
      have := harmonic_nonneg B
      positivity

theorem fixed_modulus {c q N : ℕ} (cp : 0<c) (qp : 0<q) (np : 0<N) (B : ℕ) :
    (∑ n ∈ (Ioc N B).filter (fun n => q∣c*n),(n.divisors.card:ℝ)/(n:ℝ)^2) ≤
      5*c*(q.divisors.card:ℝ)*(harmonic (c*B)+1)/(q*N) := by
  let sub := (Ioc N B).filter (fun n => q∣c*n)
  let big := (Ioc (c*N) (c*B)).filter (fun z => q∣z)
  let f (n : ℕ) := (n.divisors.card:ℝ)/(n:ℝ)^2
  have into {n} (hn : n∈sub) : c*n∈big := by
    obtain ⟨h,d⟩ := mem_filter.1 hn
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨Nat.mul_lt_mul_of_pos_left (mem_Ioc.1 h).1 cp,
      Nat.mul_le_mul_left c (mem_Ioc.1 h).2⟩,d⟩
  have inj : Set.InjOn (fun n => c*n) (sub:Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left cp h
  have cr : (0:ℝ)<c := by exact_mod_cast cp
  calc
    _ ≤ ∑ n ∈ sub,(c:ℝ)^2*f (c*n) := by
      apply sum_le_sum
      intro n hn
      have npos := (mem_Ioc.1 (mem_filter.1 hn).1).1.trans' np
      have tau : (n.divisors.card:ℝ)≤(c*n).divisors.card := by
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (Nat.mul_pos cp npos).ne' (dvd_mul_left ..))
      apply (div_le_div_of_nonneg_right tau (sq_nonneg _)).trans_eq
      dsimp only [f]
      push_cast
      field_simp
    _ = (c:ℝ)^2*∑ n ∈ sub.image (fun z => c*z),f n := by rw [sum_image inj,mul_sum]
    _ ≤ (c:ℝ)^2*∑ n ∈ big,f n := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨z,hz,rfl⟩ := mem_image.1 hn
        exact into hz
      · intros; dsimp [f]; positivity
    _ ≤ (c:ℝ)^2*(5*(q.divisors.card:ℝ)*(harmonic (c*B)+1)/(q*(c*N:ℕ))) :=
      mul_le_mul_of_nonneg_left (reduced_weight qp (Nat.mul_pos cp np) (c*B)) (sq_nonneg _)
    _ = _ := by push_cast; field_simp

#print axioms reduced_weight
#print axioms fixed_modulus
end ThreeCubesResearch.HBMTranslatedReducedWeight
