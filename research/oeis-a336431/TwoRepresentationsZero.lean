import ZeroRoots
import ZeroCertificate

namespace A336431

open OMA.S_oeis_a336431

private lemma annular_base_properties {m : ℕ} (hm : m ∈ annularBases) :
    0 < m ∧ m ∣ 4800 ∧ Nat.IsPractical m := by
  have base (a b t : ℕ) (ha : 1 ≤ a) (ht : 0 < t) (hh : t ≤ sigma (2^a*3^b)+1) :=
    A373687.practical_family ha ht hh
  have five (m : ℕ) (hp : Nat.IsPractical m) (hh : 5 ≤ sigma m + 1) :=
    A373687.practical_mul (n:=5) hp (by decide) hh
  simp only [annularBases, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨by decide, by decide, ?_⟩
  · exact base 4 0 5 (by decide) (by decide) (by decide +kernel)
  · exact base 5 1 1 (by decide) (by decide) (by decide +kernel)
  · exact five 20 (base 2 0 5 (by decide) (by decide) (by decide +kernel)) (by decide +kernel)
  · exact base 3 1 5 (by decide) (by decide) (by decide +kernel)
  · exact five 30 (base 1 1 5 (by decide) (by decide) (by decide +kernel)) (by decide +kernel)
  · exact base 5 0 5 (by decide) (by decide) (by decide +kernel)
  · exact base 6 1 1 (by decide) (by decide) (by decide +kernel)
  · exact five 40 (base 3 0 5 (by decide) (by decide) (by decide +kernel)) (by decide +kernel)
  · exact base 4 1 5 (by decide) (by decide) (by decide +kernel)
  · exact base 2 1 25 (by decide) (by decide) (by decide +kernel)
  · exact base 6 0 5 (by decide) (by decide) (by decide +kernel)
  · exact base 4 0 25 (by decide) (by decide) (by decide +kernel)
  · exact base 5 1 5 (by decide) (by decide) (by decide +kernel)
  · exact base 3 1 25 (by decide) (by decide) (by decide +kernel)
  · exact base 5 0 25 (by decide) (by decide) (by decide +kernel)
  · exact base 6 1 5 (by decide) (by decide) (by decide +kernel)
  · exact base 4 1 25 (by decide) (by decide) (by decide +kernel)
  · exact base 6 0 25 (by decide) (by decide) (by decide +kernel)
  · exact base 5 1 25 (by decide) (by decide) (by decide +kernel)
  · exact base 6 1 25 (by decide) (by decide) (by decide +kernel)

private lemma annular_scale {n : ℕ} (hn : 20000 ≤ n) :
    ∃ j : ℕ, 20000*(2^j)^2 ≤ n ∧ n ≤ 80000*(2^j)^2 := by
  let P := fun j : ℕ => n < 20000*(2^j)^2
  have hex : ∃ j, P j := by
    refine ⟨n, ?_⟩
    dsimp [P]
    nlinarith [Nat.lt_two_pow_self (n:=n)]
  have hf := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra! hz
    rw [show Nat.find hex = 0 by omega] at hf
    simp [P] at hf
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hh := Nat.find_min hex (show j < Nat.find hex by omega)
  rw [hj] at hf
  simp only [P,pow_succ] at hf
  dsimp [P] at hh
  exact ⟨j,by omega,by nlinarith only [hf]⟩

lemma heptagonal_period (x z M : ℤ) : H (x+2*M*z) ≡ H x [ZMOD M] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(10*x*z+10*M*z^2-3*z),?_⟩
  nlinarith only [twice_heptagonal x,twice_heptagonal (x+2*M*z)]

private theorem annular_witness {n : ℕ} (hn : 20000 ≤ n) {r : ℤ}
    (hr : (n%3=0 ∧ (r = 0 ∨ r = 3)) ∨ (n%3=1 ∧ Allowed r)) : ∃ k ∈ heptagonalIndices n, k%2=r%2 := by
  obtain ⟨j,hlo,hhi⟩ := annular_scale hn
  let D := 2^j
  have hD : 0 < D := by dsimp [D]; positivity
  have ht : 0 < 1600*D := by positivity
  have hsm : (1600*D) ∣ 10^(6+j) := by
    rw [pow_add]
    exact Nat.mul_dvd_mul (by decide : 1600 ∣ 10^6) (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) j)
  have roots : ∃ v : ℤ, -(3*(1600*D:ℕ):ℤ) ≤ v ∧ v ≤ 3*(1600*D:ℕ) ∧
      v%6=r ∧ H v ≡ (n:ℤ) [ZMOD 3*(1600*D:ℕ)] := by
    rcases hr with ⟨hres,hrr⟩|⟨hres,hrr⟩
    · exact short_root_zero ht ⟨_,hsm⟩ (by exact_mod_cast hres) hrr
    · have hs30 := hsm.trans (pow_dvd_pow_of_dvd (by decide : 10 ∣ 30) (6+j))
      exact short_root ht ⟨_,hs30⟩ (by exact_mod_cast hres) hrr
  obtain ⟨v,hvl,hvh,hvr,hvn⟩ := roots
  let u := if 0 ≤ v then v else v+9600*(D:ℤ)
  have hvlo : -(4800*(D:ℤ)) ≤ v := by push_cast at hvl; linarith
  have hvhi : v ≤ 4800*(D:ℤ) := by push_cast at hvh; linarith
  have hDI : (1:ℤ) ≤ D := by exact_mod_cast hD
  obtain ⟨m,hm,z,hs,hb⟩ := annular_cover_zero (u:=u) (n:=(n:ℤ)) (D:=(D:ℤ)) hDI
    (by dsimp [u]; split <;> omega) (by dsimp [u]; split <;> omega) (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  obtain ⟨hmpos,hdiv,hpr⟩ := annular_base_properties hm
  let M := m*D
  let k := u+2*(m:ℤ)*D*z
  have heven : k%2=r%2 := by
    have hr2 : v%2=r%2 := by omega
    have hpar : 2*(m:ℤ)*D*z=2*((m:ℤ)*D*z) := by ring
    dsimp [k,u]; split <;> rw [hpar] <;> omega
  have hmod : H k ≡ (n:ℤ) [ZMOD (M:ℤ)] := by
    have hbig : H v ≡ (n:ℤ) [ZMOD 4800*(D:ℤ)] := by
      convert hvn using 1
      push_cast
      ring
    have hmD : (M:ℤ) ∣ 4800*(D:ℤ) := by
      dsimp [M]
      exact mul_dvd_mul_right (by exact_mod_cast hdiv) _
    have hu : H u ≡ H v [ZMOD 4800*(D:ℤ)] := by
      dsimp [u]; split
      · exact Int.ModEq.refl _
      · rw [show v+9600*(D:ℤ) = v+2*(4800*(D:ℤ))*1 by ring]
        exact heptagonal_period v 1 (4800*(D:ℤ))
    have hk : H k ≡ H u [ZMOD (M:ℤ)] := by
      have hkval : k = u+2*(M:ℤ)*z := by dsimp [k,M]; ring
      rw [hkval]
      exact heptagonal_period u z (M:ℤ)
    exact hk.trans ((hu.trans hbig).of_dvd hmD)
  obtain ⟨w,hw⟩ := hmod.dvd
  change (n:ℤ)-H k=(M:ℤ)*w at hw
  have hM : 0 < M := Nat.mul_pos hmpos hD
  have hwpos : 0 < w := by
    by_contra! hw'
    have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ M by positivity) hw'
    change H k < n at hs
    omega
  lift w to ℕ using hwpos.le
  have hwN : M*w ≤ m*sigma m*D^2 := by
    exact_mod_cast (show (M:ℤ)*w ≤ m*(sigma m:ℤ)*(D:ℤ)^2 by rw [←hw]; exact hb)
  have hdivsum := Nat.mul_le_mul_left M (sigma_scale hmpos hD)
  have hbound : w ≤ sigma M := Nat.le_of_mul_le_mul_left (calc
    M*w ≤ m*sigma m*D^2 := hwN
    _ = M*(D*sigma m) := by dsimp [M];ring
    _ ≤ M*sigma M := hdivsum) hM
  have hwp : 0<w := by exact_mod_cast hwpos
  have hp := A373687.practical_mul (practical_doubling hmpos hpr j) hwp (Nat.le_succ_of_le hbound)
  refine ⟨k,⟨M*w,⟨Nat.mul_pos hM hwp,?_⟩,?_⟩,heven⟩
  · intro s hs'
    exact hp s hs'
  · change (n:ℤ) = ((M*w:ℕ):ℤ) + H k
    push_cast; omega

private lemma two_of_parities {n : ℕ} {a b : ℤ} (ha : a ∈ heptagonalIndices n)
    (hb : b ∈ heptagonalIndices n) (hab : a ≠ b) : 2 ≤ (heptagonalIndices n).ncard := by
  have hsub : ({a,b} : Finset ℤ) ⊆ (finite_indices n).toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    simp at hx
    rcases hx with rfl|rfl <;> assumption
  have h := Finset.card_le_card hsub
  rw [Finset.card_pair hab,←Set.ncard_eq_toFinset_card _ (finite_indices n)] at h
  exact h

/-- Every multiple of three from 20,000 onward has an index of each parity. -/
theorem two_representations_zero {n : ℕ} (hn : 20000 ≤ n) (hres : n%3=0) :
    2 ≤ (heptagonalIndices n).ncard := by
  obtain ⟨a,ha,ha2⟩ := annular_witness hn (r:=0) (Or.inl ⟨hres,Or.inl rfl⟩)
  obtain ⟨b,hb,hb2⟩ := annular_witness hn (r:=3) (Or.inl ⟨hres,Or.inr rfl⟩)
  exact two_of_parities ha hb (by omega)

/-- The same annuli give both parities in the class one modulo three. -/
theorem two_representations_one {n : ℕ} (hn : 20000 ≤ n) (hres : n%3=1) :
    2 ≤ (heptagonalIndices n).ncard := by
  obtain ⟨a,ha,ha2⟩ := annular_witness hn (r:=1) (Or.inr ⟨hres,Or.inl rfl⟩)
  obtain ⟨b,hb,hb2⟩ := annular_witness hn (r:=2) (Or.inr ⟨hres,Or.inr (Or.inl rfl)⟩)
  exact two_of_parities ha hb (by omega)

end A336431

#print axioms A336431.two_representations_zero
