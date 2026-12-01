import DensityMoments
import DensityPeriodicApprox

namespace SomuTran.Density
open Filter Topology

/-- The residues at which none of the candidate odd primes admits a simple square root. -/
noncomputable def noSquareSplitRows (P : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (∏ p∈P,p)).filter fun n => ∀ p∈P, ¬Good 4 n p

lemma squarePrimeEligible {p : ℕ} (hp : 5 ≤ p) : ¬p ∣ 4-2 := by
  intro hd
  exact (by omega : ¬p≤2) (Nat.le_of_dvd (by decide : 0 < 4-2) hd)

/-- For k distinct candidate primes, the fraction of residues with no simple root is
at most (2/3)^k. CRT gives the product over the entire period. -/
theorem noSquareSplitRows_bound (P : Finset ℕ) (hP : ∀ p∈P,p.Prime ∧ 5 ≤ p) :
    ((noSquareSplitRows P).card:ℝ) ≤ (∏ p∈P,p:ℕ)*(2/3:ℝ)^P.card := by
  classical
  let f (p : ℕ) (x : ZMod p) : ℝ := if splitAt 4 p x then 0 else 1
  let W := ∏ p∈P,p
  have sum_eq : ((noSquareSplitRows P).card:ℝ) =
      ∑ n∈Finset.range W, ∏ p∈P, f p (n:ZMod p) := by
    unfold noSquareSplitRows
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro n hn
    split_ifs with h
    · symm
      apply Finset.prod_eq_one
      intro p hp
      have hno : ¬splitAt 4 p (n:ZMod p) := fun hx => h p hp
        ⟨(hP p hp).1,(hP p hp).2,squarePrimeEligible (hP p hp).2,hx⟩
      simp [f,hno]
    · push Not at h
      obtain ⟨p,hp,hh⟩ := h
      have hx : splitAt 4 p (n:ZMod p) := hh.2.2.2
      symm
      exact Finset.prod_eq_zero hp (by simp [f,hx])
  rw [sum_eq,crt_product_sum P (fun p hp => (hP p hp).1)]
  calc
    _ ≤ ∏ p : P,(p.val:ℝ)*(2/3:ℝ) := by
      apply Finset.prod_le_prod
      · intro p _
        exact Finset.sum_nonneg fun x _ => by dsimp [f];split <;> norm_num
      · intro p _
        let : NeZero p.val := ⟨(hP p p.property).1.ne_zero⟩
        let S := Finset.univ.filter (splitAt 4 p.val)
        have hc := local_split_card (s:=4) (hP p p.property).1 (hP p p.property).2
          (squarePrimeEligible (hP p p.property).2)
        let T := Finset.univ.filter (fun x : ZMod p.val => ¬splitAt 4 p.val x)
        have hadd : S.card+T.card=p.val := by simpa [S,T] using
          (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=splitAt 4 p.val))
        have he : (∑ x : ZMod p.val,f p.val x) = (T.card:ℝ) := by
          simp only [T,Finset.card_filter,f,ite_not]
          push_cast
          rfl
        rw [he]
        change p.val ≤ 3*S.card at hc
        have hle : 3*T.card ≤ 2*p.val := by omega
        exact_mod_cast (by linarith [show (3:ℝ)*T.card ≤ 2*p.val by exact_mod_cast hle] :
          (T.card:ℝ) ≤ p.val*(2/3:ℝ))
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_coe]
      congr 1
      push_cast
      exact Finset.prod_attach P (fun p => (p:ℝ))

/-- Exact density of the no-split rows with its explicit error bound. -/
theorem noSquareSplit_density (P : Finset ℕ) (hP : ∀ p∈P,p.Prime ∧ 5 ≤ p) :
    ∃ d : ℝ, d ≤ (2/3:ℝ)^P.card ∧
      Tendsto (fun X : ℕ => (propCount (fun n => ∀ p∈P,¬Good 4 n p) X:ℝ)/X) atTop (𝓝 d) := by
  classical
  let W := ∏ p∈P,p
  have hW : 0 < W := Finset.prod_pos fun p hp => (hP p hp).1.pos
  have herr := noSquareSplitRows_bound P hP
  refine ⟨((noSquareSplitRows P).card:ℝ)/W,(div_le_iff₀ (by exact_mod_cast hW : (0:ℝ)<W)).2 ?_,?_⟩
  · simpa [W,mul_comm] using herr
  have he : (fun n => ∀ p∈P,¬Good 4 n p) =
      fun n => n%W ∈ noSquareSplitRows P := by
    funext n
    apply propext
    simp only [noSquareSplitRows,Finset.mem_filter,Finset.mem_range]
    have hn := Nat.mod_lt n hW
    have hd (p) (hp : p∈P) : p ∣ W := Finset.dvd_prod_of_mem _ hp
    exact ⟨fun h => ⟨hn,fun p hp hh => h p hp ((good_periodic (hd p hp)).1 hh)⟩,
      fun h p hp hh => h.2 p hp ((good_periodic (hd p hp)).2 hh)⟩
  rw [he]
  exact density_of_residues hW _ (Finset.filter_subset ..)

end SomuTran.Density
#print axioms SomuTran.Density.noSquareSplitRows_bound
#print axioms SomuTran.Density.noSquareSplit_density
