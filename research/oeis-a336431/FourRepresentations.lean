import HeptagonalRoots
import HeptagonalScales
import OMAStatements.S_oeis_a336431

namespace A336431
open OMA.S_oeis_a336431

lemma hept_nonneg (k : ℤ) : 0 ≤ H k := by
  have hk : 0 ≤ k*(5*k-3) := by
    by_cases h : 0 < k
    · exact mul_nonneg h.le (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  unfold H
  omega

lemma finite_indices (n : ℕ) : (heptagonalIndices n).Finite := by
  apply (Set.finite_Icc (-(2*(n:ℤ)+2)) (2*(n:ℤ)+2)).subset
  rintro k ⟨t,ht,he⟩
  have hlim : k*(5*k-3) ≤ 2*(n:ℤ)+1 := by omega
  constructor <;> nlinarith only [hlim,sq_nonneg (k-1),sq_nonneg k]

lemma residue_witness {n : ℕ} (hn : 5186160 < n) (hres : n%3=1)
    {r : ℤ} (hr : Allowed r) : ∃ k ∈ heptagonalIndices n, k%6=r := by
  obtain ⟨T,hT,hsm,hpr,hlo,hhi⟩ := adequate_scale hn
  let M := 3*T
  have hm : 0 < M := by dsimp [M]; omega
  obtain ⟨k,hk0,hk1,hkr,hkn⟩ := short_root hT hsm (n:=(n:ℤ)) (by exact_mod_cast hres) hr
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

theorem four_representations {n : ℕ} (hn : 5186160 < n) (hres : n%3=1) :
    4 ≤ (heptagonalIndices n).ncard := by
  obtain ⟨a,ha,ha'⟩ := residue_witness hn hres (r:=1) (Or.inl rfl)
  obtain ⟨b,hb,hb'⟩ := residue_witness hn hres (r:=2) (Or.inr (Or.inl rfl))
  obtain ⟨c,hc,hc'⟩ := residue_witness hn hres (r:=4) (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨d,hd,hd'⟩ := residue_witness hn hres (r:=5) (Or.inr (Or.inr (Or.inr rfl)))
  let s : Finset ℤ := {a,b,c,d}
  have hsub : (s:Set ℤ) ⊆ heptagonalIndices n := by
    intro k hk
    simp [s] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> assumption
  have hh := Set.ncard_le_ncard hsub (finite_indices n)
  rw [Set.ncard_coe_finset] at hh
  have hcard : s.card=4 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem (by simp; omega),Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),Finset.card_singleton]
  omega
end A336431
