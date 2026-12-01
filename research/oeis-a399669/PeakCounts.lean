import MeanNewSummands
import LogarithmicCounts

namespace A399669
open Filter Topology

private lemma progression_size (m a L X : ℕ) :
    ((Finset.range (X+1)).filter fun n => L<n ∧ n ≡ a [MOD m]).card ≤ X/m+1 := by
  let I := (Finset.range (X+1)).filter fun n => L<n ∧ n ≡ a [MOD m]
  apply (Finset.card_le_card_of_injOn (s:=I) (t:=Finset.range (X/m+1)) (fun n => n/m) ?_ ?_).trans_eq (Finset.card_range _)
  · intro n hn
    have h := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro n hn n' hn' h
    have he : n%m=n'%m := (Finset.mem_filter.1 hn).2.2.trans (Finset.mem_filter.1 hn').2.2.symm
    have h1 := Nat.div_add_mod n m
    have h2 := Nat.div_add_mod n' m
    dsimp at h
    rw [h,he] at h1
    omega

private lemma mass_le_progression_rich (L m a X : ℕ) {T : ℝ} (hT : 0≤T) :
    (previousMass L m a L X:ℝ) ≤ ((X/m:ℕ)+1:ℕ)*T +
      (richAbove L m a X T).card*((2*X).primeCounting:ℝ) := by
  classical
  let I := (Finset.range (X+1)).filter fun n => L<n ∧ n ≡ a [MOD m]
  let G := richAbove L m a X T
  let f (n : ℕ) := ((newAcross L n).card:ℝ)
  have hG : I.filter (fun n => T < f n) = G := by ext n; simp [I,G,richAbove,f,and_assoc]
  have hs := Finset.sum_filter_add_sum_filter_not I (fun n => T<f n) f
  rw [hG] at hs
  have hbig : ∑ n∈G,f n ≤ G.card*((2*X).primeCounting:ℝ) := by
    apply Finset.sum_le_card_nsmul _ _ _ _ |>.trans_eq (nsmul_eq_mul ..)
    intro n hn
    have hh := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
    dsimp [f]
    exact_mod_cast counts_le_primeCounting (L:=L) (show n≤X by omega)
  have hsmall : ∑ n∈I.filter (fun n => ¬T<f n),f n ≤ ((X/m+1:ℕ):ℝ)*T := by
    have h := Finset.sum_le_card_nsmul (I.filter (fun n => ¬T<f n)) f T
      (fun n hn => le_of_not_gt (Finset.mem_filter.1 hn).2)
    rw [nsmul_eq_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hT)
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset ..)).trans (progression_size m a L X)
  unfold previousMass
  push_cast
  change ∑ n∈I,f n ≤ _
  push_cast at hsmall
  linarith only [hs,hbig,hsmall]

/-- A large mean per member of an index progression forces many large counts. -/
theorem peaks_of_mean (L m a : ℕ) (hm : 0 < m) {A : ℝ} (hA : 0 ≤ A)
    (hbig : 8*A < m*meanCoefficient m a) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in atTop,
      d*((X:ℝ)/Real.log X) ≤ (richAbove L m a X (A*X/(Real.log X)^2)).card := by
  let b := meanCoefficient m a
  have hb : 0 < b := meanCoefficient_pos m a hm
  obtain ⟨C,hC,hU⟩ := uniform_count_cap
  have hM := (previousMass_asymptotic L m a L hm).eventually
    (lt_mem_nhds (show b/2 < b by linarith))
  refine ⟨b/(4*C),by positivity,?_⟩
  filter_upwards [hM,hU,eventually_ge_atTop (max 2 m)] with X hmass hcap hX
  let W := (X:ℝ)/Real.log X
  let T := A*X/(Real.log X)^2
  let G := ((richAbove L m a X T).card:ℝ)
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1<X by omega)
  have hx0 : 0 < (X:ℝ) := by linarith
  have hlog := Real.log_pos hx
  have hW : 0 < W := by dsimp [W];positivity
  have hT : 0 ≤ T := by dsimp [T];positivity
  have hcoef : A ≤ (m:ℝ)*b/8 := by dsimp [b];linarith
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hdiv : ((X/m:ℕ):ℝ)*m ≤ X := by exact_mod_cast Nat.div_mul_le_self X m
  have hXm : (m:ℝ) ≤ X := by exact_mod_cast (show m≤X by omega)
  have hi : ((X/m:ℕ):ℝ)+1 ≤ 2*X/m := by rw [le_div_iff₀ hm0];nlinarith
  have hs := mass_le_progression_rich L m a X hT
  have hg : 0 ≤ G := by dsimp [G];positivity
  have hbad : (((X/m+1:ℕ):ℝ))*T ≤ b/4*W^2 := by
    push_cast
    calc
      _ ≤ (2*X/m)*T := mul_le_mul_of_nonneg_right hi hT
      _ ≤ (2*X/m)*(((m:ℝ)*b/8)*X/(Real.log X)^2) := by dsimp [T];gcongr
      _ = _ := by dsimp [W];field_simp;ring
  have hrich : G*((2*X).primeCounting:ℝ) ≤ G*(C*W) := mul_le_mul_of_nonneg_left hcap hg
  change b/2 < (previousMass L m a L X:ℝ)*(Real.log X/X)^2 at hmass
  have hmass' : b/2*W^2 ≤ previousMass L m a L X := by
    have he : (Real.log X/X)^2*W^2=1 := by dsimp [W];field_simp
    have h := mul_le_mul_of_nonneg_right hmass.le (sq_nonneg W)
    rwa [mul_assoc,he,mul_one] at h
  change b/(4*C)*W ≤ G
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<4*C)]
  apply le_of_mul_le_mul_right (a:=W) _ hW
  change (previousMass L m a L X:ℝ) ≤ _+G*_ at hs
  nlinarith only [hmass',hs,hbad,hrich]

end A399669
#print axioms A399669.peaks_of_mean
