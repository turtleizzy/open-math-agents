import Dec30QCSecNorm

/-! An exact degree-nine root test on normalized levels and a rejected root outside them. -/
namespace ThreeCubesResearch.QC

open SecantMap

def Normal (n : ℤ) : Prop := ∀ p : ℕ, p.Prime → p%3=1 → ¬(p:ℤ)^3 ∣ n

theorem fiber_clean {n s : ℤ} {l u z : ℚ} (hv : Normal n) (hz : z ≠ 0)
    (hn : n ≠ 0) (hp : z^3+n ≠ 0) (hs : s ≠ 0)
    (h : (s:ℚ)^3+3*s*l^2+4*u^3=4*(n:ℚ)) :
    ImageAt n s l u z ↔ fiber (n:ℚ) s l u z = 0 := by
  rw [fiber_iff hz (by exact_mod_cast hn) hp (by exact_mod_cast hs) h]
  refine ⟨And.left,fun hf => ⟨hf,?_⟩⟩
  intro hc
  obtain ⟨p,ha,hb,hd⟩ := disc_exception hz hn hp hs h hf hc
  exact hv p ha hb hd

theorem fiber_generic {n s : ℤ} {l u z : ℚ} (hv : Normal n)
    (hn : ∀ x : ℚ, x^3 ≠ n) (hd : ∀ x : ℚ, 2*x^3 ≠ n)
    (h : (s:ℚ)^3+3*s*l^2+4*u^3=4*(n:ℚ)) :
    ImageAt n s l u z ↔ fiber (n:ℚ) s l u z = 0 := by
  have hn' : (n:ℚ) ≠ 0 := by simpa [ne_comm] using hn 0
  have hs : s ≠ 0 := by
    intro e
    rw [e] at h
    push_cast at h
    exact hn u (by linarith)
  have hp : z^3+n ≠ 0 := by
    intro e
    exact hn (-z) (by linarith)
  by_cases hz : z = 0
  · subst z
    refine ⟨fiber_zero (by exact_mod_cast hs),fun hf => ?_⟩
    apply False.elim
    apply hd (s/2)
    apply mul_left_cancel₀ (pow_ne_zero 3 hn')
    unfold fiber at hf
    linear_combination -hf/8
  · exact fiber_clean hv hz (by exact_mod_cast hn') hp hs h

theorem rejected_root :
    let n : ℚ := -46305
    let s : ℚ := -54
    let l : ℚ := -20
    let u : ℚ := 21
    let z : ℚ := 42
    s^3+3*s*l^2+4*u^3=4*n ∧ fiber n s l u z=0 ∧ ¬ImageAt n s l u z := by
  dsimp only
  have h : (-54:ℚ)^3+3*(-54)*(-20)^2+4*21^3=4*(-46305) := by norm_num
  refine ⟨h,by norm_num [fiber],?_⟩
  rw [fiber_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) h]
  norm_num [coeff,prod]

#print axioms fiber_clean
#print axioms fiber_generic
#print axioms rejected_root

end ThreeCubesResearch.QC
