import FiniteLog
import PrimeBitmap
import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1

/-! Integer interval certificates for the original filtered progression sum. -/
namespace GoldbachFinite
open Finset

def packBase : ℕ := 2097152

def tag (bits n p : ℕ) : ℕ :=
  if primeTest bits p && decide (n%p ≠ 0) then logIndex p * packBase + 1 else 0

def scan (bits n d : ℕ) (lo len acc : ℕ) : ℕ :=
  match len with
  | 0 => acc
  | k+1 => scan bits n d (lo+1) k (acc + tag bits n (n-d*lo))

lemma scan_sum (bits n d lo len acc : ℕ) :
    scan bits n d lo len acc = acc + ∑ k ∈ range len, tag bits n (n-d*(lo+k)) := by
  induction len generalizing lo acc with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan, ih, sum_range_succ']
    simp only [Nat.add_zero]
    rw [show (fun i => tag bits n (n - d * (lo + 1 + i))) =
      (fun i => tag bits n (n - d * (lo + (i+1)))) by funext i; congr 3; omega]
    omega

lemma scan_append (bits n d lo len extra : ℕ) :
    scan bits n d lo (len+extra) 0 =
      scan bits n d lo len 0 + scan bits n d (lo+len) extra 0 := by
  simp only [scan_sum, zero_add, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_assoc]

theorem scan_merge {bits n d lo len extra a b : ℕ}
    (h1 : scan bits n d lo len 0 = a) (h2 : scan bits n d (lo+len) extra 0 = b) :
    scan bits n d lo (len+extra) 0 = a+b := (scan_append ..).trans (congrArg₂ (·+·) h1 h2)

def candidates (n d : ℕ) := (Icc 1 (n-2)).filter (fun p => p.Prime ∧ p.Coprime n ∧ d ∣ n-p)

private lemma candidate_image {N n d : ℕ} (hn : n≤N) (hd : 2≤d) :
    let t := (range (n/d)).filter (fun j => primeTest (sieve N) (n-d*(1+j)) &&
      decide (n%(n-d*(1+j)) ≠ 0))
    candidates n d = t.image (fun j => n-d*(1+j)) := by
  classical
  intro t
  ext p
  constructor
  · intro hp
    obtain ⟨hI,hp,hc,hdp⟩ := mem_filter.mp hp
    have hpn := (mem_Icc.mp hI).2
    have hpp := (mem_Icc.mp hI).1
    have hsub : 0<n-p := by omega
    let k := (n-p)/d
    have hkMul : d*k=n-p := Nat.mul_div_cancel' hdp
    have hk : 0<k := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hdp) hsub
    have hkN : k≤n/d := Nat.div_le_div_right (Nat.sub_le n p)
    have hidx : 1+(k-1) = k := by omega
    have hval : n-d*(1+(k-1))=p := by rw [hidx,hkMul]; omega
    refine mem_image.mpr ⟨k-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,hval⟩
    rw [hval]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(prime_test_spec (by omega : p≤N)).mpr hp,
      fun h0 => (hp.coprime_iff_not_dvd.mp hc) (Nat.dvd_of_mod_eq_zero h0)⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨hjR,hflag⟩ := mem_filter.mp hj
    have hjN : j+1 ≤ n/d := Nat.succ_le_of_lt (mem_range.mp hjR)
    have hjM : d*(1+j) ≤ n := by
      rw [Nat.add_comm 1 j, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).mp hjN
    have hv : n-d*(1+j)≤N := (Nat.sub_le ..).trans hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hflag
    obtain ⟨hprime,hmod⟩ := hflag
    have hp := (prime_test_spec hv).mp hprime
    have hpos : d ≤ d*(1+j) := by nlinarith
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨hp.one_le,by omega⟩,hp,hp.coprime_iff_not_dvd.mpr
      (fun hdiv => hmod (Nat.mod_eq_zero_of_dvd hdiv)),
      by rw [Nat.sub_sub_self hjM]; exact dvd_mul_right _ _⟩

theorem row_spec {N n d : ℕ} (hn : n≤N) (hd : 2≤d) :
    scan (sieve N) n d 1 (n/d) 0 =
      (∑ p ∈ candidates n d, logIndex p)*packBase + (candidates n d).card := by
  classical
  let t := (range (n/d)).filter (fun j => primeTest (sieve N) (n-d*(1+j)) &&
    decide (n%(n-d*(1+j)) ≠ 0))
  let f := fun j : ℕ => n-d*(1+j)
  have hm (j : ℕ) (hj : j∈t) : d*(1+j)≤n := by
    rw [add_comm 1 j,mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega)).mp (mem_range.mp (mem_filter.mp hj).1)
  have inj : Set.InjOn f (↑t) := by
    intro a ha b hb h
    have := hm a ha
    have := hm b hb
    change n-d*(1+a) = n-d*(1+b) at h
    have hab := Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (show d*(1+a)=d*(1+b) by omega)
    omega
  have heq : candidates n d = t.image f := candidate_image hn hd
  have hcard : t.card = ∑ _j ∈ t, (1 : ℕ) := by simp
  rw [heq, card_image_of_injOn inj, sum_image inj, sum_mul, hcard,
    ← sum_add_distrib, scan_sum, zero_add]
  dsimp [t,f]
  conv_rhs => rw [sum_filter]
  rfl

def active (n : ℕ) :=
  (Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => d.Coprime n ∧ 2≤d ∧ Squarefree d)

noncomputable def filteredWeight (n : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 (Nat.sqrt (n/Nat.sqrt (Nat.sqrt n)))).filter (fun d => d.Coprime n),
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log d *
      |(∑ p ∈ candidates n d, Real.log p) - n/(d.totient : ℝ)|

lemma filtered_weight_active (n : ℕ) :
    filteredWeight n = ∑ d ∈ active n, Real.log d *
      |(∑ p ∈ candidates n d, Real.log p) - n/(d.totient:ℝ)| := by
  unfold filteredWeight active
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro d hd
  by_cases hc : d.Coprime n
  · by_cases hsq : Squarefree d
    · by_cases hd2 : 2≤d
      · simp [hsq,hd2]
      · have : d=1 := by have := (mem_Icc.mp hd).1; omega
        simp [this]
    · simp [hsq,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  · simp [hc]

private lemma row_bound {N n d M z : ℕ} (hn : n≤N) (hN : N≤1000000) (hd : 2≤d)
    (hz : scan (sieve N) n d 1 (n/d) 0 = z)
    (hlo : n*scale ≤ d.totient*(6931*(z/packBase)+M))
    (hhi : d.totient*(6932*(z/packBase+z%packBase)) ≤ n*scale+d.totient*M) :
    scale * |(∑ p ∈ candidates n d, Real.log p) - n/(d.totient:ℝ)| ≤ M := by
  let s := candidates n d
  let J := ∑ p ∈ s, logIndex p
  have hcard : s.card < packBase := by
    have hb := card_le_card (filter_subset (fun p : ℕ => p.Prime ∧ p.Coprime n ∧ d ∣ n-p) (Icc 1 (n-2)))
    dsimp [s,candidates,packBase]
    simp only [Nat.card_Icc] at hb
    omega
  have heq : z = J*packBase+s.card := hz.symm.trans (row_spec hn hd)
  have hzdiv : z/packBase=J := by rw [heq,Nat.mul_comm J packBase,Nat.mul_add_div (by decide : 0<packBase),Nat.div_eq_of_lt hcard,add_zero]
  have hzmod : z%packBase=s.card := by simp [heq,Nat.mod_eq_of_lt hcard]
  rw [hzdiv] at hlo hhi
  rw [hzmod] at hhi
  have hloR : (n:ℝ)*scale ≤ (d.totient:ℝ)*(6931*(J:ℝ)+M) := by exact_mod_cast hlo
  have hhiR : (d.totient:ℝ)*(6932*((J:ℝ)+s.card)) ≤ (n:ℝ)*scale+d.totient*M := by exact_mod_cast hhi
  have hloglo : 6931*(J:ℝ) ≤ scale*∑ p ∈ s, Real.log p := by
    dsimp [J]
    rw [Nat.cast_sum,mul_sum,mul_sum]
    apply sum_le_sum
    intro p hp
    have hp0 := (mem_Icc.mp (mem_filter.mp hp).1).1
    simpa [logLo] using (log_bounds hp0).1
  have hloghi : scale*(∑ p ∈ s, Real.log p) ≤ 6932*((J:ℝ)+s.card) := by
    dsimp [J]
    rw [Nat.cast_sum,mul_sum]
    have he : (∑ p ∈ s, ((logIndex p:ℝ)+1)) = (∑ p ∈ s, (logIndex p:ℝ)) + s.card := by simp [sum_add_distrib]
    rw [← he, mul_sum]
    apply sum_le_sum
    intro p hp
    have hp0 := (mem_Icc.mp (mem_filter.mp hp).1).1
    simpa [logHi] using (log_bounds hp0).2
  have hφ : 0<(d.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0<d))
  change scale * |(∑ p ∈ s, Real.log p) - n/(d.totient:ℝ)| ≤ M
  rw [← abs_of_nonneg (by positivity : 0 ≤ (scale:ℝ)) , ← abs_mul, abs_le]
  have hh : ((n:ℝ)/d.totient)*d.totient = n := div_mul_cancel₀ _ hφ.ne'
  constructor
  · apply le_of_mul_le_mul_right (a := (d.totient:ℝ)) _ hφ
    nlinarith [mul_le_mul_of_nonneg_left hloglo hφ.le, congrArg (fun x => x*(scale:ℝ)) hh]
  · apply le_of_mul_le_mul_right (a := (d.totient:ℝ)) _ hφ
    nlinarith [mul_le_mul_of_nonneg_left hloghi hφ.le, congrArg (fun x => x*(scale:ℝ)) hh]

theorem finite_certify {N n : ℕ} (hn : n≤N) (hN : N≤1000000) (Z M : ℕ→ℕ)
    (hz : ∀ d ∈ active n, scan (sieve N) n d 1 (n/d) 0 = Z d)
    (hb : ∀ d ∈ active n, n*scale ≤ d.totient*(6931*(Z d/packBase)+M d) ∧
      d.totient*(6932*(Z d/packBase+Z d%packBase)) ≤ n*scale+d.totient*M d)
    (hs : 5*(∑ d ∈ active n, logHi d*M d) ≤ n*scale^2) :
    filteredWeight n ≤ (1/5:ℝ)*n := by
  have hSpos : (0:ℝ)<(scale:ℝ)^2 := by norm_num [scale]
  apply le_of_mul_le_mul_right (a := (scale:ℝ)^2) _ hSpos
  rw [filtered_weight_active, sum_mul]
  calc
    _ ≤ ∑ d ∈ active n, ((logHi d:ℝ)*M d) := by
      apply sum_le_sum
      intro d hd
      have hd2 := (mem_filter.mp hd).2.2.1
      have hr := row_bound hn hN hd2 (hz d hd) (hb d hd).1 (hb d hd).2
      have hl := (log_bounds (by omega : 0<d)).2
      have hprod := mul_le_mul hl hr (mul_nonneg (by positivity) (abs_nonneg _)) (by positivity)
      calc
        _ = ((scale:ℝ)*Real.log d) * (scale * |(∑ p ∈ candidates n d, Real.log p) - n/(d.totient:ℝ)|) := by ring
        _ ≤ _ := hprod
    _ ≤ _ := by
      have h : (5:ℝ)*(∑ d ∈ active n, ((logHi d:ℝ)*M d)) ≤ (n:ℝ)*scale^2 := by exact_mod_cast hs
      linarith

#print axioms GoldbachFinite.finite_certify
end GoldbachFinite
