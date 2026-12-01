import DensityRoots

namespace SomuTran.Density

/-- The local square condition, written on residue classes rather than integers. -/
def splitAt (s p : ℕ) (x : ZMod p) : Prop :=
  ∃ r : ZMod p, r ≠ 0 ∧ r^2=((s-4:ℕ):ZMod p)^2+8*((s-2:ℕ):ZMod p)*x

noncomputable instance (s p : ℕ) : DecidablePred (splitAt s p) := fun _ => Classical.propDecidable _

noncomputable def localWeight (s p : ℕ) (x : ZMod p) : ℝ := by
  classical
  exact if splitAt s p x then (p:ℝ)/(p+1) else 1

lemma localWeight_pos (s p : ℕ) (hp : 0 < p) (x : ZMod p) : 0 < localWeight s p x := by
  unfold localWeight
  split <;> positivity

/-- At least one third of residues have nonzero square discriminant. The
representatives 1 through floor((p−1)/2) give different nonzero squares. -/
theorem local_split_card {s p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : ¬p ∣ s-2) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    p ≤ 3*(Finset.univ.filter (splitAt s p)).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let A := (8:ZMod p)*((s-2:ℕ):ZMod p)
  let B := ((s-4:ℕ):ZMod p)^2
  have h2 : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    exact (ZMod.natCast_eq_zero_iff ..).not.mpr fun h => (by omega : ¬p≤2) (Nat.le_of_dvd (by decide) h)
  have hA : A ≠ 0 := by
    have h8 : (8:ZMod p) ≠ 0 := by rw [show (8:ZMod p)=2^3 by norm_num]; exact pow_ne_zero 3 h2
    exact mul_ne_zero h8 ((ZMod.natCast_eq_zero_iff ..).not.mpr ha)
  let f (u : ℕ) := (((u:ZMod p)^2-B)/A)
  let I := Finset.Icc 1 ((p-1)/2)
  let G := Finset.univ.filter (splitAt s p)
  have hf (u : ℕ) (hu : u∈I) : f u ∈ G := by
    obtain ⟨hu1,hu2⟩ := Finset.mem_Icc.mp hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(u:ZMod p), (ZMod.natCast_eq_zero_iff ..).not.mpr ?_,?_⟩
    · exact fun h => (by omega : ¬p≤u) (Nat.le_of_dvd hu1 h)
    · change (u:ZMod p)^2=B+A*(((u:ZMod p)^2-B)/A)
      field_simp
      ring
  have hi : (I:Set ℕ).InjOn f := by
    intro u hu v hv h
    obtain ⟨hu1,hu2⟩ := Finset.mem_Icc.mp hu
    obtain ⟨hv1,hv2⟩ := Finset.mem_Icc.mp hv
    have he : (u:ZMod p)^2=(v:ZMod p)^2 :=
      sub_left_injective ((div_left_inj' hA).mp h)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · have hm := (ZMod.natCast_eq_natCast_iff ..).mp he
      simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : u<p),Nat.mod_eq_of_lt (by omega : v<p)] using hm
    · have hz : ((u+v:ℕ):ZMod p)=0 := by push_cast; rw [he]; ring
      have hd := (ZMod.natCast_eq_zero_iff ..).mp hz
      have := Nat.le_of_dvd (by omega : 0<u+v) hd
      omega
  have h := Finset.card_le_card_of_injOn f hf hi
  have hlen : I.card=(p-1)/2 := by simp [I]
  change p ≤ 3*G.card
  omega

/-- Averaging the reciprocal abundance factor at a prime gives exponential decay. -/
theorem local_mean {s p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : ¬p ∣ s-2) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (∑ x : ZMod p, localWeight s p x) ≤ (p:ℝ)*Real.exp (-(1/(6*(p:ℝ)))) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let G := Finset.univ.filter (splitAt s p)
  have hc : (p:ℝ) ≤ 3*(G.card:ℝ) := by exact_mod_cast local_split_card hp hp5 ha
  have hP : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1≤p)
  have hP0 : (0:ℝ) < p := by linarith
  have he (x : ZMod p) : localWeight s p x = 1-(if splitAt s p x then 1/((p:ℝ)+1) else 0) := by
    unfold localWeight
    split_ifs <;> field_simp <;> ring
  have hsum : (∑ x : ZMod p, localWeight s p x) = (p:ℝ)-G.card/((p:ℝ)+1) := by
    simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    rw [← Finset.sum_filter]
    simp [G,div_eq_mul_inv]
  have hfrac : (1:ℝ)/6 ≤ G.card/((p:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hscale : (p:ℝ)*(1/(6*(p:ℝ)))=1/6 := by field_simp
  have hd := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (1/(6*(p:ℝ)))) hP0.le
  rw [mul_sub,mul_one,hscale] at hd
  linarith
end SomuTran.Density
