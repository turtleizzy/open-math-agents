import Dec30QCBoxShift

/-! An elementary height descent for s² + a² and s² + 16a². -/
namespace ThreeCubesResearch.QC

namespace Box

private theorem class_of_params {u a c d e : ℚ} (ha : 0 < a)
    (h : u*d = e) (h₁ : (u+1)*d = c) (h₂ : (u+16)*a^2 = e*c) :
    (u+1)*(u+16)*a^2 = c^2*u ∧ IsSquare (u*(u+1)*(u+16)) := by
  have he : (u+1)*(u+16)*a^2 = c^2*u := by
    rw [mul_assoc,h₂,← h,← h₁]
    ring
  refine ⟨he,(isSquare_iff_exists_sq _).mpr ⟨u*c/a,?_⟩⟩
  rw [div_pow,eq_div_iff (pow_ne_zero _ ha.ne')]
  linear_combination u*he

theorem descend {u : ℚ} {a c d e t : ℕ} (hu : 4 < u) (ha : 0 < a)
    (ha' : 5*a < c) (hc : c < 2*t) (hd : 4*d < t) (he : d+e = c)
    (h : u*d = e) (h₁ : (u+1)*d = c) (h₂ : (u+16)*a^2 = (e:ℚ)*c) :
    ∃ w, HasBox w ∧ w^2 < 8*t := by
  obtain ⟨h₃,hs⟩ := class_of_params (by exact_mod_cast ha) h h₁ h₂
  rcases classify (by linarith) hs with h₄|h₄
  · have hv : (u+16)*d = (↑(e+16*d):ℚ) := by push_cast; linear_combination h
    obtain ⟨w,hw,hb⟩ := height h₄ (by omega) hv
    exact ⟨w,hw,by omega⟩
  obtain ⟨k,hk⟩ := multiple_five h₄ he h₁ h₂
  have h₅ := shift h₄ hu (by exact_mod_cast ha) (by exact_mod_cast ha') h₃
  have hv : (4*((c:ℚ)+5*a)/(c-5*(a:ℚ))+16)*(↑(k-a):ℚ) =
      (↑(4*(c-3*a)):ℚ) := by
    have hk' : (c:ℚ) = 5*k := by exact_mod_cast hk
    have hn : (c:ℚ)-5*a ≠ 0 := (sub_pos.mpr (by exact_mod_cast ha' :
      (5:ℚ)*a < c)).ne'
    rw [Nat.cast_sub (show a ≤ k by omega),Nat.cast_mul,
      Nat.cast_sub (show 3*a ≤ c by omega)]
    push_cast
    field_simp
    rw [hk']
    ring
  obtain ⟨w,hw,hb⟩ := height h₅ (by omega) hv
  exact ⟨w,hw,by omega⟩

theorem smaller {t : ℕ} (h : HasBox t) : ∃ w, HasBox w ∧ w < t := by
  obtain ⟨s,a,b,hs,ha,hb,ht⟩ := h
  have hsb : s < b := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by nlinarith)
  have hab : a < b := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by nlinarith)
  have hbt : b < t := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by nlinarith)
  have hat : 4*a < t := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by nlinarith)
  have hba : b < s+a := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
    (by nlinarith [Nat.mul_pos hs ha])
  have ht₈ : 8 ≤ t := by omega
  let d := b-s
  let e := t+s
  let c := b+t
  have hd : 0 < d := by unfold d; omega
  have h₀ : d+e = c := by unfold d e c; omega
  have ha' : 5*a < c := by unfold c; omega
  have hc : c < 2*t := by unfold c; omega
  have hd' : 4*d < t := by unfold d; omega
  let u : ℚ := (e:ℚ)/d
  have hu : 4 < u := by
    apply (lt_div_iff₀ (by positivity : (0:ℚ)<d)).mpr
    exact_mod_cast (show 4*d < e by unfold e; omega)
  have hdq : (0:ℚ)<d := by positivity
  have h : u*d=e := clear_fraction hd rfl
  have h₁ : (u+1)*d=c := by rw [← h₀];push_cast;linear_combination h
  have h₂ : (u+16)*a^2=(e:ℚ)*c := by
    apply mul_right_cancel₀ hdq.ne'
    rw [show (u+16)*a^2*(d:ℚ) = ((e:ℚ)+16*d)*a^2 by linear_combination (a:ℚ)^2*h]
    have hb' : (b:ℚ)^2 = (s:ℚ)^2+a^2 := by exact_mod_cast hb
    have ht' : (t:ℚ)^2 = (s:ℚ)^2+16*(a:ℚ)^2 := by exact_mod_cast ht
    unfold d e c
    rw [Nat.cast_sub hsb.le]
    push_cast
    linear_combination -((t:ℚ)+s)*hb' - ((b:ℚ)-s)*ht'
  obtain ⟨w,hw,hw'⟩ := descend hu ha ha' hc hd' h₀ h h₁ h₂
  refine ⟨w,hw,?_⟩
  apply (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
  nlinarith

theorem impossible (t : ℕ) : ¬HasBox t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro h
    obtain ⟨w,hw,hw'⟩ := smaller h
    exact ih w hw' hw

#print axioms descend
#print axioms smaller
#print axioms impossible

end Box

end ThreeCubesResearch.QC
