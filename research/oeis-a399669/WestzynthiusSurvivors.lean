import WestzynthiusSieve

namespace A399669.Westzynthius
open Finset Filter Real Topology

/-- The integers left uncovered by the small and intermediate sieving primes. -/
def survivors (A Z Y : ℕ) (P : Finset ℕ) :=
  (Icc 1 (A*Y)).filter fun t => (∀p∈P, ¬ t ≡ 1 [MOD p]) ∧ ∀p∈Y.primesLE, Z<p → ¬p∣t

/-- An unsmoothed survivor is a small multiple of a prime greater than Y. -/
theorem survivors_split (A Z Y : ℕ) (P : Finset ℕ) :
    (survivors A Z Y P).card ≤ ((A*Y).smoothNumbersUpTo (Z+1)).card+
      ∑ m∈Icc 1 A,(eligible m P (A*Y)).card := by
  let T (m : ℕ) := (eligible m P (A*Y)).image (fun q => m*q)
  have hs : survivors A Z Y P ⊆ (A*Y).smoothNumbersUpTo (Z+1) ∪ (Icc 1 A).biUnion T := by
    intro t ht
    obtain ⟨hI,hw,hmid⟩ := mem_filter.1 ht
    obtain ⟨ht1,htA⟩ := mem_Icc.1 hI
    by_cases hs : t∈Nat.smoothNumbers (Z+1)
    · exact mem_union_left _ (Nat.mem_smoothNumbersUpTo.2 ⟨htA,hs⟩)
    rw [Nat.mem_smoothNumbers'] at hs
    push Not at hs
    obtain ⟨q,hq,hqt,hZ⟩ := hs
    have hqY : Y<q := lt_of_not_ge fun hqY => hmid q (Nat.mem_primesLE.2 ⟨hqY,hq⟩) hZ hqt
    have hqA := (Nat.le_of_dvd ht1 hqt).trans htA
    obtain ⟨m,he⟩ := hqt
    have hm0 : 0 < m := by by_contra! h;simp [show m=0 by omega] at he;omega
    have hmA : m≤A := by
      apply Nat.le_of_mul_le_mul_right _ hq.pos
      calc
        m*q = t := (Nat.mul_comm ..).trans he.symm
        _ ≤ A*Y := htA
        _ ≤ A*q := Nat.mul_le_mul_left _ hqY.le
    have ht : m*q=t := (Nat.mul_comm ..).trans he.symm
    exact mem_union_right _ (mem_biUnion.2 ⟨m,mem_Icc.2 ⟨hm0,hmA⟩,mem_image.2
      ⟨q,mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hqA,hq⟩,by simpa only [ht] using hw⟩,ht⟩⟩)
  apply (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left _ _))
  exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem exists_sparse_survivors (A : ℕ) (hA : 0<A) :
    ∃ (P : Finset ℕ) (Z : ℕ), (∀p∈P,p.Prime ∧ A<p ∧ p≤Z) ∧ A≤Z ∧
      ∀ᶠ Y : ℕ in atTop, ((survivors A Z Y P).card:ℝ)*log Y/Y < 1/10 := by
  have hA0 : (0:ℝ)<A := by exact_mod_cast hA
  let ε := 1/(40*(A:ℝ)^2)
  have hε : 0<ε := by dsimp [ε];positivity
  obtain ⟨P,hP,hsmall⟩ := sparse_eligible A hε
  let Z := A+∑p∈P,p
  refine ⟨P,Z,fun p hp => ⟨(hP p hp).1,(hP p hp).2,?_⟩,Nat.le_add_right ..,?_⟩
  · exact (single_le_sum (f:=fun n : ℕ => n) (fun _ _ => Nat.zero_le _) hp).trans (Nat.le_add_left ..)
  have hscale : Tendsto (fun Y : ℕ => A*Y) atTop atTop :=
    tendsto_atTop_mono (fun Y => Nat.le_mul_of_pos_left _ hA) tendsto_id
  have hs := (smooth_negligible A Z).eventually_lt_const (by norm_num : (0:ℝ)<1/20)
  filter_upwards [hscale.eventually hsmall,hs,eventually_ge_atTop (2:ℕ)] with Y hqy hs h2
  have hy : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
  have hY : (Y:ℝ) ≤ ((A*Y:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left Y hA
  have hlog := log_le_log hy hY
  have hl0 : 0 ≤ log (Y:ℝ) := log_nonneg (by exact_mod_cast (show 1≤Y by omega))
  have hw : 0≤log (Y:ℝ)/Y := div_nonneg hl0 hy.le
  have hq (m : ℕ) (hm : m∈Icc 1 A) : ((eligible m P (A*Y)).card:ℝ)*(log Y/Y) ≤ A*ε := by
    have he := hqy m hm
    calc
      _ ≤ ((eligible m P (A*Y)).card:ℝ)*(log (A*Y:ℕ)/Y) := by gcongr
      _ = (A:ℝ)*(((eligible m P (A*Y)).card:ℝ)*log (A*Y:ℕ)/(A*Y:ℕ)) := by push_cast;field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left he.le hA0.le
  have htotal : (∑ m∈Icc 1 A,((eligible m P (A*Y)).card:ℝ))*(log Y/Y) ≤ 1/40 := by
    rw [Finset.sum_mul]
    apply (sum_le_sum hq).trans
    simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    dsimp [ε]
    apply le_of_eq
    field_simp
  have hc : ((survivors A Z Y P).card:ℝ) ≤ ((A*Y).smoothNumbersUpTo (Z+1)).card+
      ∑ m∈Icc 1 A,((eligible m P (A*Y)).card:ℝ) := by exact_mod_cast survivors_split A Z Y P
  have he := mul_le_mul_of_nonneg_right hc hw
  rw [add_mul] at he
  rw [mul_div_assoc] at hs ⊢
  linarith

end A399669.Westzynthius
#print axioms A399669.Westzynthius.survivors_split
#print axioms A399669.Westzynthius.exists_sparse_survivors
