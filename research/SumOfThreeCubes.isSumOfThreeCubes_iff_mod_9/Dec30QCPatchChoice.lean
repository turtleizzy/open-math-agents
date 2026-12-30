import Dec30QCPatchProduct

/-! A uniform approximation with a large divisor avoiding an arbitrary small-height integer. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Finset
variable {Z X s i j k n d N r g q p a b M H : ℕ} {x y : ℝ} {c t u : ℤ}

structure Chosen (d Z r g : ℕ) : Prop where
  pos : 0 < r
  bound : r ≤ Z^95
  div : g ∣ r
  cop : g.Coprime d
  price : r^3 ≤ Z^99*g^2

theorem real_choice (z : 4 ≤ Z) (hd : 0 < d) (b : X^200 ≤ Z)
    (xp : 2 ≤ X) (small : d ≤ 2^X) (x : ℝ) :
    ∃ r g : ℕ, Chosen d Z r g ∧ ∃ t : ℤ, (Z:ℝ)^201 * |r*x-t|^3 ≤ (g:ℝ)^2 := by
  have pz : 0 < Z := by omega
  have rz : 1 ≤ (Z:ℝ) := by exact_mod_cast pz
  by_cases q : Quick x Z
  · obtain ⟨r,pr,s,t,e⟩ := q
    refine ⟨r,1,⟨pr,s.trans (Nat.pow_le_pow_right pz (by decide)),one_dvd _,
      Nat.coprime_one_left _,?_⟩,t,?_⟩
    · rw [one_pow,mul_one]
      apply (Nat.pow_le_pow_left s 3).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right pz (by decide)
    · rw [Nat.cast_one,one_pow]
      have u := pow_le_pow_left₀ (by positivity) e 3
      rw [mul_pow,← pow_mul,one_pow] at u
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rz
        (by decide : 201 ≤ 80*3)) (by positivity)).trans u
  obtain ⟨r,hr,l⟩ := select z q hd b xp small
  obtain ⟨lo,hi,t,e⟩ := mem hr
  have pr := (pow_pos pz _).trans_le lo
  let g := free d r
  have pg : Z^92 ≤ g := by
    apply le_of_mul_le_mul_right _ pz
    rw [show Z^92*Z=Z^93 by ring]
    exact lo.trans ((split_eq d r).ge.trans (Nat.mul_le_mul_left _ l))
  refine ⟨r,g,⟨pr,hi,free_dvd d r,free_coprime hd pr,?_⟩,t,?_⟩
  · calc
      r^3 = r*(part d r)^2*g^2 := by
        rw [mul_assoc,← mul_pow,mul_comm (part d r) g,split_eq]
        ring
      _ ≤ Z^95*Z^2*g^2 := by gcongr
      _ ≤ Z^99*g^2 := by
        rw [← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pz (by decide))
  · have h := pow_le_pow_left₀ (by positivity) e 3
    calc
      _ = (Z:ℝ)^183*((Z:ℝ)^6*|r*x-t|)^3 := by ring
      _ ≤ (Z:ℝ)^183*1^3 := by gcongr
      _ ≤ (↑(Z^92:ℕ):ℝ)^2 := by
        rw [one_pow,mul_one,Nat.cast_pow,← pow_mul]
        exact pow_le_pow_right₀ rz (by decide)
      _ ≤ _ := by gcongr

theorem choice (z : 4 ≤ Z) (hd : 0 < d) (hl : X^200 ≤ Z)
    (xp : 2 ≤ X) (small : d ≤ 2^X) (a : ℤ) {b : ℤ} (pb : 0 < b) :
    ∃ r g : ℕ, Chosen d Z r g ∧ ∃ t : ℤ, (Z:ℤ)^201 * |r*a-t*b|^3 ≤ (g:ℤ)^2*b^3 := by
  obtain ⟨r,g,h,t,e⟩ := real_choice z hd hl xp small (a/b)
  refine ⟨r,g,h,t,?_⟩
  have pr : (0:ℝ) < b := by exact_mod_cast pb
  have w := mul_le_mul_of_nonneg_right e (show (0:ℝ) ≤ (b:ℝ)^3 by positivity)
  rw [mul_assoc,← mul_pow,← abs_of_pos pr,← abs_mul] at w
  rw [abs_of_pos pr,show (r*((a:ℝ)/b)-t)*b=r*(a:ℝ)-t*b by field_simp] at w
  exact_mod_cast w

#print axioms choice

end
end Patch

end ThreeCubesResearch.QC
