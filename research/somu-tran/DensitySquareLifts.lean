import DensitySeedTransfer

namespace SomuTran.Density
open Filter Topology

/-- A nonzero square modulo an odd prime is a square modulo each power.
On the coset of one simple root the difference quotient is a unit. -/
lemma square_lifts {ℓ n : ℕ} (h : Good 4 n ℓ) (j : ℕ) :
    1 ≤ Nat.card (Roots 1 0 n (ℓ^j)) := by
  obtain ⟨pl,h5,_,w,hw,hw2⟩ := h
  let : Fact ℓ.Prime := ⟨pl⟩
  let : NeZero (ℓ^j) := ⟨pow_ne_zero _ pl.ne_zero⟩
  have hfour : (4:ZMod ℓ) ≠ 0 := by
    change ((4:ℕ):ZMod ℓ) ≠ 0
    exact (ZMod.natCast_eq_zero_iff ..).not.2 (fun hd => (by omega : ¬ℓ≤4) (Nat.le_of_dvd (by decide) hd))
  let r := (w/4).val
  have hr : (r:ZMod ℓ)=w/4 := ZMod.natCast_zmod_val _
  have hs : (r:ZMod ℓ)^2=n := by
    rw [hr]
    field_simp [hfour]
    norm_num at hw2
    linear_combination hw2
  have hcop : ℓ.Coprime (2*r) := pl.coprime_iff_not_dvd.2 (fun hdiv => by
    obtain hd|hd := pl.dvd_mul.1 hdiv
    · exact (by omega : ¬ℓ≤2) (Nat.le_of_dvd (by decide) hd)
    · exact (div_ne_zero hw hfour) (hr.symm.trans ((ZMod.natCast_eq_zero_iff ..).2 hd)))
  obtain ⟨u,v,hbez⟩ := hcop.isCoprime
  push_cast at hbez
  obtain ⟨z,hz⟩ : (ℓ:ℤ) ∣ (n:ℤ)-(r:ℤ)^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
    push_cast
    rw [hs,sub_self]
  let t := (z:ZMod (ℓ^j)).val
  have ht := one_root_pow ℓ (2*r) t ℓ j pl.ne_zero (fun a => by
    refine ⟨u+v*a,-v,?_⟩
    push_cast
    linear_combination hbez)
  rw [Nat.card_eq_fintype_card] at ht ⊢
  obtain ⟨⟨x,hx⟩⟩ := Fintype.card_pos_iff.1 ht
  have hcast : (t:ZMod (ℓ^j))=(z:ZMod (ℓ^j)) := ZMod.natCast_zmod_val _
  rw [hcast] at hx
  push_cast at hx
  have hcastz := congrArg (fun a : ℤ => (a:ZMod (ℓ^j))) hz
  push_cast at hcastz
  apply Fintype.card_pos_iff.2
  refine ⟨⟨(ℓ:ZMod (ℓ^j))*x-r,?_⟩⟩
  simp only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,sub_zero]
  linear_combination (ℓ:ZMod (ℓ^j))*hx - hcastz

/-- On each square-root seed class, almost every integer has any prescribed
fixed number of distinct square indices with positive practical remainders. -/
theorem square_seed_almost_all {ℓ : ℕ} (pl : ℓ.Prime) (K : ℕ) :
    Tendsto (fun X : ℕ => (propCount (fun n =>
      (Good 4 n ℓ ∧ n%seedPeriod ℓ∈seedRows 4 ℓ) → ManyRepresentations 4 K n) X:ℝ)/X)
      atTop (𝓝 1) :=
  almost_all_seeded_lifts (a:=1) (b:=0) (by decide) (by decide) (by decide) (by decide)
    pl (fun n => Good 4 n ℓ) (fun _ h j => square_lifts h j) K

end SomuTran.Density
#print axioms SomuTran.Density.square_lifts
#print axioms SomuTran.Density.square_seed_almost_all
