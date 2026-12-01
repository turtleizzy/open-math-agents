import Mathlib

namespace A373687
open Finset

/-- Excess multiplicity of an image is bounded by the number of unordered equal-image pairs. -/
lemma card_le_image_add_equal_pairs {β : Type*} [DecidableEq β]
    (s : Finset ℕ) (f : ℕ → β) :
    s.card ≤ (s.image f).card +
      ((s ×ˢ s).filter (fun t => t.1 < t.2 ∧ f t.1 = f t.2)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let t := (s ×ˢ s).filter (fun p => p.1 < p.2 ∧ f p.1 = f p.2)
    let v := ((insert i s) ×ˢ (insert i s)).filter (fun p => p.1 < p.2 ∧ f p.1 = f p.2)
    have htv : t ⊆ v := by
      intro p hp
      obtain ⟨⟨h1,h2⟩,hh⟩ : (p.1∈s ∧ p.2∈s) ∧ _ := by simpa [t] using hp
      simpa [v] using And.intro (And.intro (Or.inr h1) (Or.inr h2)) hh
    rw [card_insert_of_notMem hi, image_insert]
    change s.card + 1 ≤ (insert (f i) (s.image f)).card + v.card
    change s.card ≤ (s.image f).card + t.card at ih
    by_cases h : f i ∈ s.image f
    · rw [insert_eq_of_mem h]
      obtain ⟨j,hj,hji⟩ := mem_image.mp h
      have hne : j ≠ i := by rintro rfl; contradiction
      have hproper : t ⊂ v := by
        apply Finset.ssubset_iff_of_subset htv |>.mpr
        by_cases hl : j < i
        · exact ⟨(j,i),by simp [v,hj,hl,hji],by simp [t,hi]⟩
        · exact ⟨(i,j),by simp [v,hj,show i < j by omega,hji],by simp [t,hi]⟩
      have hh := card_lt_card hproper
      omega
    · rw [card_insert_of_notMem h]
      have hh := card_le_card htv
      omega

/-- Elements of a single residue class in an initial interval occupy distinct quotient blocks. -/
lemma card_single_residue {s : Finset ℕ} {U A : ℕ}
    (hs : ∀ k ∈ s, k ≤ U) (hm : ∀ k ∈ s, ∀ l ∈ s, k ≡ l [MOD A]) :
    s.card ≤ U/A+1 := by
  have h := card_le_card_of_injOn (s := s) (t := range (U/A+1)) (fun k => k/A)
    (by intro k hk; exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs k hk))))
    (by
      intro k hk l hl hh
      have hmod := hm k hk l hl
      rw [Nat.ModEq] at hmod
      dsimp at hh
      calc
        k = k%A + A*(k/A) := (Nat.mod_add_div k A).symm
        _ = l := by rw [hmod,hh,Nat.mod_add_div])
  simpa using h

end A373687

namespace A373687

def pent (k : ℕ) : ℕ := k*(3*k-1)/2

lemma twice_pent (k : ℕ) : 2*pent k+k=3*k^2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  have hpar : Even (k*(3*k-1)) := by
    rcases Nat.even_or_odd k with he|ho
    · exact he.mul_right _
    · have he : Even (3*k-1) := by obtain ⟨j,hj⟩ := ho; exact ⟨3*j+1, by omega⟩
      exact he.mul_left _
  rw [pent,Nat.two_mul_div_two_of_even hpar,Nat.mul_sub,Nat.mul_one]
  have hh : k ≤ k*(3*k) := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.sub_add_cancel hh]
  ring

/-- The gap of a collision is an odd multiple of 3^b. Its companion linear factor
is a multiple of 2^(a+1). The strict bound on the gap excludes the even branch. -/
lemma collision_support {a b k u : ℕ} (hu : 0 < u)
    (hbound : u < 2^(a+1)*3^b)
    (h : pent k ≡ pent (k+u) [MOD 2^a*3^b]) :
    3^b ∣ u ∧ Odd u ∧ 2^(a+1) ∣ 3*(2*k+u)-1 := by
  let F := 3*(2*k+u)-1
  have hF : F+1=3*(2*k+u) := by dsimp [F]; omega
  have hi := twice_pent k
  have hj := twice_pent (k+u)
  have hd : 2*pent k + u*F = 2*pent (k+u) := by nlinarith [congrArg (fun x : ℕ => u*x) hF]
  have hm : 0 ≡ u*F [MOD 2*(2^a*3^b)] := by
    apply Nat.ModEq.add_left_cancel' (2*pent k)
    simpa only [Nat.add_zero, hd] using h.mul_left' 2
  have hdiv : 2^(a+1)*3^b ∣ u*F := by
    simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hm.dvd'
  have h3 : 3^b ∣ u*F := (dvd_mul_left (3^b) (2^(a+1))).trans hdiv
  have h2 : 2^(a+1) ∣ u*F := (dvd_mul_right (2^(a+1)) (3^b)).trans hdiv
  have hc3 : Nat.Coprime 3 F := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have h3u := (hc3.pow_left b).dvd_of_dvd_mul_right h3
  have hodd : Odd u := by
    by_contra hn
    obtain ⟨v,hv⟩ := (Nat.not_odd_iff_even.mp hn)
    have hc2 : Nat.Coprime 2 F := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have h2u := (hc2.pow_left (a+1)).dvd_of_dvd_mul_right h2
    have h23 : Nat.Coprime (2^(a+1)) (3^b) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    exact (Nat.not_le.mpr hbound) (Nat.le_of_dvd hu (h23.mul_dvd_of_dvd_of_dvd h2u h3u))
  exact ⟨h3u,hodd,(hodd.coprime_two_left.pow_left (a+1)).dvd_of_dvd_mul_left h2⟩

lemma same_gap_congruent {a k l u : ℕ}
    (hk : 2^(a+1) ∣ 3*(2*k+u)-1) (hl : 2^(a+1) ∣ 3*(2*l+u)-1) (hu : 0 < u) :
    k ≡ l [MOD 2^a] := by
  have h1 : 1 ≡ 3*(2*k+u) [MOD 2^(a+1)] := (Nat.modEq_iff_dvd' (by omega)).2 hk
  have h2 : 1 ≡ 3*(2*l+u) [MOD 2^(a+1)] := (Nat.modEq_iff_dvd' (by omega)).2 hl
  have h3 : 2*k+u ≡ 2*l+u [MOD 2^(a+1)] :=
    Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 3).pow_left (a+1)) (h1.symm.trans h2)
  apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
  simpa [pow_succ, Nat.mul_comm] using h3.add_right_cancel' u
end A373687

namespace A373687
open Finset

/-- Explicit upper bound for all unordered collisions, with one summand per possible odd gap. -/
lemma collision_count {a b L : ℕ} (hL : L < 2^(a+1)*3^b) :
    let A := 2^a
    let B := 3^b
    let H := (L/B+1)/2
    let S := range (L+1)
    let C := (S ×ˢ S).filter (fun t => t.1 < t.2 ∧ pent t.1 % (A*B) = pent t.2 % (A*B))
    C.card ≤ ∑ t ∈ range H, ((L-(2*t+1)*B)/A+1) := by
  intro A B H S C
  let gap (t : ℕ) := (2*t+1)*B
  let K (t : ℕ) := S.filter (fun k => k+gap t ≤ L ∧ pent k ≡ pent (k+gap t) [MOD A*B])
  let P (t : ℕ) := (K t).image (fun k => (k,k+gap t))
  have hcover : C ⊆ (range H).biUnion P := by
    rintro ⟨k,l⟩ hc
    obtain ⟨hp,hlt,hm⟩ := mem_filter.mp hc
    obtain ⟨hk,hl⟩ := mem_product.mp hp
    have hle : l ≤ L := by simpa [S,Nat.lt_succ_iff] using hl
    let u := l-k
    have hu : 0 < u := Nat.sub_pos_of_lt hlt
    have hlu : l=k+u := by dsimp [u]; omega
    have hs := collision_support (a:=a) (b:=b) (k:=k) (u:=u) hu (by omega) (by simpa [Nat.ModEq,← hlu,A,B] using hm)
    obtain ⟨j,hj⟩ := hs.1
    have ho : Odd j := by
      by_contra h
      have he := (Nat.not_odd_iff_even.mp h).mul_left B
      exact Nat.not_even_iff_odd.mpr hs.2.1 (hj ▸ he)
    obtain ⟨t,ht⟩ := ho
    have hg : u=gap t := by rw [hj,ht]; simp [gap,B,Nat.mul_comm]
    apply mem_biUnion.mpr
    refine ⟨t,mem_range.mpr ?_,mem_image.mpr ⟨k,?_,?_⟩⟩
    · have hb : 0 < B := by dsimp [B]; positivity
      have hlim : (2*t+1)*B ≤ L := by change gap t ≤ L; omega
      have hh := (Nat.le_div_iff_mul_le hb).mpr hlim
      dsimp [H]
      omega
    · apply mem_filter.mpr
      exact ⟨hk,by omega,by simpa [Nat.ModEq,← hg,← hlu] using hm⟩
    · simp [← hg,← hlu]
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ ∑ t ∈ range H, (P t).card := card_biUnion_le
    _ ≤ _ := by
      apply sum_le_sum
      intro t ht
      apply le_trans card_image_le
      apply card_single_residue
      · intro k hk
        have := (mem_filter.mp hk).2.1
        dsimp [gap] at this
        omega
      · intro k hk l hl
        obtain ⟨_,hk',hmk⟩ := mem_filter.mp hk
        obtain ⟨_,hl',hml⟩ := mem_filter.mp hl
        have hu : 0 < gap t := by dsimp [gap,B]; positivity
        have hb : gap t < 2^(a+1)*3^b := by omega
        exact same_gap_congruent (collision_support hu hb hmk).2.2 (collision_support hu hb hml).2.2 hu
end A373687

namespace A373687
open Finset

/-- Sum the per-gap estimate after clearing its denominator. -/
lemma sum_gap_budget {A B L : ℕ} (hB : 0 < B) :
    let H := (L/B+1)/2
    A*(∑ t ∈ range H, ((L-(2*t+1)*B)/A+1))+B*H^2 ≤ H*(L+A) := by
  intro H
  have hodd (m : ℕ) : ∑ i ∈ range m, (2*i+1) = m^2 := by
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; ring
  have hgap : ∑ t ∈ range H, ((2*t+1)*B) = B*H^2 := by rw [← sum_mul,hodd,mul_comm]
  rw [← hgap,mul_sum,← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ range H, (L+A) := by
      apply sum_le_sum; intro t ht
      have ht' := mem_range.mp ht
      have hh : 2*t+1 ≤ L/B := by dsimp [H] at ht'; omega
      have hle := (Nat.le_div_iff_mul_le hB).mp hh
      have hd := Nat.div_mul_le_self (L-(2*t+1)*B) A
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm A]
      omega
    _ = _ := by simp

lemma density_arithmetic {A B H L C I : ℝ}
    (hA : 0 < A) (hB : 9 ≤ B) (hL : 3*L=2*A*B)
    (hH : 2*B*H ≤ L+B) (hC : A*C+B*H^2 ≤ H*(L+A))
    (hi : L+1 ≤ I+C) : A*B < 2*I := by
  have hB0 : 0 < B := by linarith
  have hdis : 4*A*B*C ≤ L^2+4*A*B*H := by
    nlinarith only [mul_le_mul_of_nonneg_left hC (by positivity : (0:ℝ) ≤ 4*B),sq_nonneg (L-2*B*H)]
  have hbound : 4*A*B*C ≤ L^2+2*A*(L+B) := by
    linarith [show (2*A)*(2*B*H) ≤ (2*A)*(L+B) from mul_le_mul_of_nonneg_left hH (by positivity)]
  by_contra! hn
  have hlo : 2*(L+1) ≤ A*B+2*C := by linarith
  have heq : L=2*A*B/3 := by linarith
  rw [heq] at hlo hbound
  have hpos : 0 < A^2*B*(B-6) := mul_pos (by positivity) (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left hlo (by positivity : (0:ℝ) ≤ 4*A*B),hbound,hpos,mul_pos hA hB0]

lemma pent_density (a b : ℕ) (_ha : 3 ≤ a) (hb : 2 ≤ b) :
    let M := 2^a*3^b
    let L := 2*M/3
    M < 2*((range (L+1)).image (fun k => pent k % M)).card := by
  intro M L
  let A := 2^a
  let B := 3^b
  let H := (L/B+1)/2
  let S := range (L+1)
  let f := fun k => pent k % M
  let C := ((S ×ˢ S).filter (fun t => t.1 < t.2 ∧ f t.1 = f t.2)).card
  let I := (S.image f).card
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 9 ≤ B := by dsimp [B]; calc
    _ = 3^2 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hb
  have hB0 : 0 < B := by omega
  have hL : 3*L=2*A*B := by
    have hd : 3 ∣ 2*M := by
      apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_right
      exact dvd_pow_self 3 (by omega : b ≠ 0)
    dsimp [L]
    rw [Nat.mul_div_cancel' hd]
    dsimp [M,A,B]; ring
  have hH : 2*B*H ≤ L+B := by
    have hh : 2*H ≤ L/B+1 := by dsimp [H]; omega
    have h := Nat.mul_le_mul_right B hh
    rw [Nat.add_mul,Nat.one_mul] at h
    have hh' := Nat.div_mul_le_self L B
    calc
      _ = (2*H)*B := by ring
      _ ≤ _ := by omega
  have hi : L+1 ≤ I+C := by simpa only [S,card_range] using card_le_image_add_equal_pairs S f
  have hLlt : L < 2^(a+1)*3^b := by
    rw [pow_succ]; change L < A*2*B
    have hpos : 0 < A*B := Nat.mul_pos hA hB0
    rw [Nat.mul_comm A 2,Nat.mul_assoc]; rw [Nat.mul_assoc] at hL
    omega
  have hc : C ≤ ∑ t ∈ range H, ((L-(2*t+1)*B)/A+1) := collision_count hLlt
  have hC : A*C+B*H^2 ≤ H*(L+A) :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left A hc) _).trans (sum_gap_budget hB0)
  change A*B < 2*I
  exact_mod_cast density_arithmetic (A:=(A:ℝ)) (B:=(B:ℝ)) (H:=(H:ℝ)) (L:=(L:ℝ)) (C:=(C:ℝ)) (I:=(I:ℝ))
    (by exact_mod_cast hA) (by exact_mod_cast hB) (by exact_mod_cast hL) (by exact_mod_cast hH)
    (by exact_mod_cast hC) (by exact_mod_cast hi)
end A373687
