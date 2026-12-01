import SevenScales
import AnnularCover

namespace A336431.Seven
open OMA.S_oeis_a336431

private lemma index_identity14 (v r : ℤ) :
    H (14*v+r)=H r+7*(70*v^2+(10*r-3)*v) := by
  nlinarith only [twice_heptagonal (14*v+r),twice_heptagonal r]

private lemma short_mod_seven {T : ℕ} (hT : 0 < T) (hsm : ∃ u : ℕ,T ∣ 70^u)
    {n r : ℤ} (hr0 : 0 ≤ r) (hr14 : r < 14) (hrem : H r%7=n%7)
    (hc : IsCoprime (70:ℤ) (10*r-3)) :
    ∃ k : ℤ, -(7*T) ≤ k ∧ k ≤ 7*T ∧ k%14=r ∧ H k ≡ n [ZMOD 7*T] := by
  let : NeZero T := ⟨hT.ne'⟩
  let b := 10*r-3
  let f : ZMod T → ZMod T := fun x => 70*x^2+b*x
  obtain ⟨u,hu⟩ := hsm
  have hu' : (T:ℤ) ∣ (70:ℤ)^u := by exact_mod_cast hu
  have h_inj : Function.Injective f := by
    intro x y h
    let z : ℤ := x.val+y.val
    have hc' : IsCoprime (70:ℤ) (70*z+b) := by
      obtain ⟨c,d,hcd⟩ := hc
      exact ⟨c-d*z,d,by linear_combination hcd⟩
    have hunit := (ZMod.coe_int_isUnit_iff_isCoprime (70*z+b) T).2
      ((hc'.pow_left (m:=u)).of_isCoprime_of_dvd_left hu')
    have hunit' : IsUnit ((70:ZMod T)*(x+y)+b) := by simpa [z] using hunit
    obtain ⟨v,hv⟩ := hunit'
    have heq : (x-y)*((70:ZMod T)*(x+y)+b)=0 := by dsimp [f] at h; linear_combination h
    rw [← hv] at heq
    exact sub_eq_zero.mp (by simpa using congrArg (· * (↑v⁻¹ : ZMod T)) heq)
  have hh : 7 ∣ n-H r := by omega
  obtain ⟨s,hs⟩ := hh
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective h_inj (s:ZMod T)
  let v : ℤ := if 14*(x.val:ℤ)+r ≤ 7*T then (x.val:ℤ) else (x.val:ℤ)-T
  have hcast : (v:ZMod T)=x := by dsimp [v]; split <;> simp
  have hpoly : (70*v^2+b*v) ≡ s [ZMOD T] := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    simpa [hcast,f] using hx
  have hvl : (x.val : ℤ) < T := by exact_mod_cast x.val_lt
  have hbounds : -(7*(T:ℤ)) ≤ 14*v+r ∧ 14*v+r ≤ 7*T := by dsimp [v]; split <;> omega
  refine ⟨14*v+r,hbounds.1,hbounds.2,by omega,?_⟩
  rw [index_identity14]
  have h := (hpoly.mul_left' (c:=7)).add_left (H r)
  simpa [b,show H r+7*s=n by omega] using h

private lemma residue_witness {n : ℕ} (hn : 183826575362500 < n)
    {r : ℤ} (h0 : 0 ≤ r) (h14 : r < 14) (hrem : H r%7=(n:ℤ)%7)
    (hc : IsCoprime (70:ℤ) (10*r-3)) : ∃ k ∈ heptagonalIndices n,k%14=r := by
  obtain ⟨T,hT,hsm,hpr,hlo,hhi⟩ := adequate hn
  let M := 7*T
  have hm : 0 < M := by dsimp [M];omega
  obtain ⟨k,hk0,hk1,hkr,hkn⟩ := short_mod_seven hT hsm h0 h14 hrem hc
  have hsmall : H k < n := by
    have hl : 5*((M:ℝ))^2+3*M < 2*n := by exact_mod_cast hlo
    have hk0' : -(M:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk0
    have hk1' : (k:ℝ) ≤ M := by exact_mod_cast hk1
    have hs : (k:ℝ)*(5*k-3) < 2*n := by
      nlinarith only [hl,hk0',mul_nonneg (sub_nonneg.mpr hk1') (show 0 ≤ (M:ℝ)+k by linarith)]
    have hi : k*(5*k-3)<2*(n:ℤ) := by exact_mod_cast hs
    dsimp [H]; omega
  obtain ⟨w,hw⟩ := hkn.dvd
  have hw' : (n:ℤ)-H k=M*w := by simpa [M] using hw
  have hwpos : 0<w := by
    by_contra! hw
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℤ)≤M) hw
    omega
  lift w to ℕ using hwpos.le
  have wh : M*w ≤ n := by exact_mod_cast (show (M:ℤ)*w≤n by linarith [hept_nonneg k])
  have hbound : w ≤ sigma M := Nat.le_of_mul_le_mul_left (wh.trans hhi) hm
  have hwp : 0<w := by exact_mod_cast hwpos
  have hp := A373687.practical_mul hpr hwp (Nat.le_succ_of_le hbound)
  refine ⟨k,⟨M*w,⟨Nat.mul_pos hm hwp,?_⟩,?_⟩,hkr⟩
  · intro z hz
    obtain ⟨s,hs,hsum⟩ := hp z hz
    exact ⟨s,hs,hsum⟩
  · change (n:ℤ)=((M*w:ℕ):ℤ)+H k
    push_cast; omega

private def classes (t : ℕ) : Finset ℤ :=
  if t=0 then {0,2,7,9} else if t=4 then {3,6,10,13} else {4,5,11,12}

private theorem class_data {t : ℕ} (ht : t=0 ∨ t=4 ∨ t=6) :
    (classes t).card=4 ∧ ∀ r ∈ classes t,
      0 ≤ r ∧ r < 14 ∧ H r%7=(t:ℤ) ∧ IsCoprime (70:ℤ) (10*r-3) := by
  rcases ht with rfl|rfl|rfl
  all_goals
    constructor
    · decide +kernel
    · intro r hr
      simp [classes] at hr
      rcases hr with rfl|rfl|rfl|rfl <;> norm_num [H]

/-- Every sufficiently large integer in the three indicated residue classes has
four distinct generalized-heptagonal indices with positive practical remainders. -/
theorem four_representations_of_mod_seven {n : ℕ} (hn : 183826575362500 < n)
    (hres : n%7=0 ∨ n%7=4 ∨ n%7=6) : 4 ≤ (heptagonalIndices n).ncard := by
  obtain ⟨hcard,hdata⟩ := class_data hres
  let f (k : ℤ) := k%14
  have hsub : ((classes (n%7)):Set ℤ) ⊆ f '' (heptagonalIndices n) := by
    intro r hr
    obtain ⟨h0,h14,hh,hc⟩ := hdata r hr
    exact residue_witness hn h0 h14 (by exact_mod_cast hh) hc
  have h := Set.ncard_le_ncard hsub ((finite_indices n).image f)
  rw [Set.ncard_coe_finset,hcard] at h
  exact h.trans (Set.ncard_image_le (finite_indices n))

/-- The same count with the project's positive-practical predicate and the
generalized heptagonal polynomial both expanded. -/
theorem four_representations_expanded {n : ℕ} (hn : 183826575362500 < n)
    (hres : n%7=0 ∨ n%7=4 ∨ n%7=6) :
    4 ≤ Set.ncard {k : ℤ | ∃ t : ℕ,
      (0 < t ∧ ∀ m : ℕ, m ≤ t → ∃ S : Finset ℕ, S ⊆ t.divisors ∧ m=∑ i ∈ S,i) ∧
      (n:ℤ)=t+k*(5*k-3)/2} :=
  four_representations_of_mod_seven hn hres

end A336431.Seven

#print axioms A336431.Seven.four_representations_of_mod_seven

#print axioms A336431.Seven.four_representations_expanded
