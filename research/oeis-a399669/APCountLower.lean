import Mathlib.NumberTheory.Chebyshev
import EveryClassCounts

namespace A399669
open Filter Topology Real Chebyshev
open ArithmeticFunction hiding log

private lemma residue_sum_bound (m a B X : ℕ) :
    (∑ n∈(Finset.Ioc 0 X).filter (fun n => n ≡ a [MOD m]),vonMangoldt n) ≤
      ψ X-θ X+ (B+1:ℕ)*log (B+1:ℕ)+(primes_through m a B X).card*log X := by
  classical
  let J := (Finset.Ioc 0 X).filter (fun n => n ≡ a [MOD m])
  let T := J.filter Nat.Prime
  let E := J.filter (fun n => ¬n.Prime)
  let S := T.filter (fun n => n≤B)
  let H := T.filter (fun n => ¬n≤B)
  have hsplit : ∑ n∈J,vonMangoldt n = (∑ n∈T, vonMangoldt n)+(∑ n∈E,vonMangoldt n) :=
    (Finset.sum_filter_add_sum_filter_not J Nat.Prime _).symm
  have hsplit' : ∑ n∈T,vonMangoldt n = (∑ n∈S,vonMangoldt n)+(∑ n∈H,vonMangoldt n) :=
    (Finset.sum_filter_add_sum_filter_not T (fun n => n≤B) _).symm
  have he : (∑ n∈E,vonMangoldt n) ≤ ψ X-θ X := by
    rw [psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => vonMangoldt_nonneg)
    intro n hn
    obtain ⟨h,hp⟩ := Finset.mem_filter.1 hn
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h).1,hp⟩
  have hS : ∀ n∈S,n.Prime ∧ n≤B := by intro n hn; exact ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hn).1).2,(Finset.mem_filter.1 hn).2⟩
  have hH : ∀ n∈H, n.Prime ∧ n≤X ∧ n∈primes_through m a B X := by
    intro n hn
    obtain ⟨ht,hb⟩ := Finset.mem_filter.1 hn
    obtain ⟨hj,hp⟩ := Finset.mem_filter.1 ht
    obtain ⟨hi,ha⟩ := Finset.mem_filter.1 hj
    have hx := (Finset.mem_Ioc.1 hi).2
    exact ⟨hp,hx,Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),hp,ha,by omega⟩⟩
  have hs : (∑ n∈S,vonMangoldt n) ≤ (B+1:ℕ)*log (B+1:ℕ) := by
    calc
      _ ≤ ∑ n∈S,log (B+1:ℕ) := Finset.sum_le_sum (fun n hn => by
        rw [vonMangoldt_apply_prime (hS n hn).1]
        exact log_le_log (by exact_mod_cast (hS n hn).1.pos) (by exact_mod_cast (show n≤B+1 by have := (hS n hn).2;omega)))
      _ ≤ ∑ _∈Finset.range (B+1),log (B+1:ℕ) := Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn => Finset.mem_range.2 (by have := (hS n hn).2;omega)) (fun _ _ _ => log_nonneg (by norm_num))
      _ = _ := by simp
  have hbig : (∑ n∈H,vonMangoldt n) ≤ (primes_through m a B X).card*log X := by
    calc
      _ ≤ ∑ n∈H,log X := Finset.sum_le_sum (fun n hn => by
        rw [vonMangoldt_apply_prime (hH n hn).1]
        exact log_le_log (by exact_mod_cast (hH n hn).1.pos) (by exact_mod_cast (hH n hn).2.1))
      _ ≤ ∑ _∈primes_through m a B X,log X := Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn => (hH n hn).2.2) (by
          intro i hi _
          have hh := Finset.mem_filter.1 hi
          have hle := Finset.mem_range.1 hh.1
          have := hh.2.1.pos
          exact log_nonneg (by exact_mod_cast (show 1≤X by omega)))
      _ = _ := by simp
  change (∑ n∈J,vonMangoldt n) ≤ _
  rw [hsplit,hsplit']
  linarith

theorem primes_through_lower_of_psi (m a B : ℕ) (d : ℝ) (hd : 0<d)
    (hpsi : Tendsto (fun X : ℕ => (∑ n∈(Finset.Ioc 0 X).filter (fun n => n ≡ a [MOD m]),vonMangoldt n)/(X:ℝ))
      atTop (𝓝 d)) :
    ∀ᶠ X : ℕ in atTop, (d/2)*(X:ℝ)/log X ≤ (primes_through m a B X).card := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  let M : ℝ := (B+1:ℕ)*log (B+1:ℕ)
  have he : 0<d/4 := by positivity
  have hfrac : Tendsto (fun X : ℕ => (C*sqrt X+M)/X) atTop (𝓝 0) := by
    have hs : Tendsto (fun X : ℕ => (sqrt (X:ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h := (hs.const_mul C).add (tendsto_const_div_atTop_nhds_zero_nat M)
    rw [mul_zero,zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
    have hx : 0<(X:ℝ) := by exact_mod_cast hX
    change C*(sqrt (X:ℝ))⁻¹+M/X=(C*sqrt X+M)/X
    field_simp [hx.ne',(sqrt_pos.2 hx).ne']
    linear_combination -C * sq_sqrt hx.le
  filter_upwards [(tendsto_order.1 hpsi).1 (3*d/4) (by linarith),
    (tendsto_order.1 hfrac).2 (d/4) he,eventually_gt_atTop (1:ℕ)] with X hlow herr hX
  have hx : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hl := (lt_div_iff₀ hx).1 hlow
  have hu := (div_lt_iff₀ hx).1 herr
  have hweight := residue_sum_bound m a B X
  have hpower := hC X
  change C*sqrt X+M < _ at hu
  dsimp [M] at hu
  apply (div_le_iff₀ (log_pos (by exact_mod_cast hX))).2
  linarith

end A399669
