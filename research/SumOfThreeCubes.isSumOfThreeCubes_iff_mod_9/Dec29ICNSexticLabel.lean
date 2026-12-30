import Dec29ICNSextic
import Dec29ICNRankThreePrime

/-! Every prime dividing the coefficient has two different cube labels. -/

namespace ThreeCubesResearch.ICN.Sextic

variable {K : Type*} [Field K]

theorem coprime {n a b : K}
    (h : Y n a b ≠ 0 ∨ Z n a b ≠ 0) :
    (Z n a b = 0 → A n a b ≠ 0) ∧
    (Y n a b = 0 → B n a b ≠ 0) := by
  obtain ⟨e,f⟩ := minor n a b
  constructor
  · intro hz ha
    apply pow_ne_zero 2 (h.resolve_right (not_not.mpr hz))
    rw [hz,ha] at e
    linear_combination -e
  · intro hy hb
    apply pow_ne_zero 2 (h.resolve_left (not_not.mpr hy))
    rw [hy,hb] at f
    linear_combination -f

theorem different_labels {n a b : K} (hn : n ≠ 0) (h3 : (3:K) ≠ 0)
    (h : Y n a b ≠ 0 ∨ Z n a b ≠ 0) (hm : F n a b = 0) :
    Y n a b ≠ 0 ∧ Z n a b ≠ 0 ∧
    (A n a b/Z n a b)^3 = n ∧
    (B n a b/Y n a b)^3 = n ∧
    A n a b/Z n a b ≠ B n a b/Y n a b := by
  obtain ⟨ha,hb⟩ := coprime h
  obtain ⟨e,f⟩ := marks n a b
  rw [hm,add_zero] at e f
  have hy : Y n a b ≠ 0 := by
    intro hy
    apply pow_ne_zero 3 (hb hy)
    rw [f,hy]
    ring
  have hz : Z n a b ≠ 0 := by
    intro hz
    apply pow_ne_zero 3 (ha hz)
    rw [e,hz]
    ring
  refine ⟨hy,hz,?_,?_,?_⟩
  · rw [div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero 3 hz)]
  · rw [div_pow,f,mul_div_cancel_right₀ _ (pow_ne_zero 3 hy)]
  intro eq
  have hb₀ : B n a b ≠ 0 := by
    intro h₀
    apply mul_ne_zero hn (pow_ne_zero 3 hy)
    rw [← f,h₀]
    ring
  have eq' := (div_eq_div_iff hz hy).mp eq
  have d := eisenstein n a b
  dsimp only at d
  rw [eq',hm,mul_zero] at d
  apply mul_ne_zero h3 (pow_ne_zero 2 (mul_ne_zero hb₀ hz))
  linear_combination d

theorem split_prime {p : ℕ} [Fact p.Prime] {n a b : ZMod p}
    (hn : n ≠ 0) (h3 : (3:ZMod p) ≠ 0)
    (h : Y n a b ≠ 0 ∨ Z n a b ≠ 0) (hm : F n a b = 0) :
    p%3 ≠ 2 ∧ ∃ x : ZMod p, x^3=n := by
  obtain ⟨_,_,ex,ey,hxy⟩ := different_labels hn h3 h hm
  exact ⟨fun hp => hxy (Line.RankThree.cube_injective hp (ex.trans ey.symm)),_,ex⟩

theorem primitive {n a b : K} (h3 : (3:K) ≠ 0)
    (hn : n ≠ 1) (hm : n ≠ -1) (hp : a ≠ 0 ∨ b ≠ 0) :
    Y n a b ≠ 0 ∨ Z n a b ≠ 0 := by
  by_cases hy : Y n a b = 0
  · right
    intro hz
    have e := (secant n a b).1
    rw [hy,hz,sub_zero,(shapes a b).2.2] at e
    rcases mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left h3) with e | e
    · subst b
      have ha := hp.resolve_right (not_not.mpr rfl)
      rw [(zero_second n a).1] at hy
      exact mul_ne_zero (sub_ne_zero.mpr hn) (pow_ne_zero 2 ha) hy
    · rw [← sub_eq_zero.mp e] at hy hp
      have ha : a ≠ 0 := by
        intro h
        simp [h] at hp
      rw [(twice n a).1] at hy
      exact mul_ne_zero (show n+1 ≠ 0 from fun e =>
        hm (by linear_combination e)) (mul_ne_zero h3 (pow_ne_zero 2 ha)) hy
  exact Or.inl hy

theorem isotropic {a b : K} (h3 : (3:K) ≠ 0) (ha : a ≠ 0) (hd : D a b = 0) :
    L a b ≠ 0 ∧ T a b ≠ 0 := by
  have nt : t a b ≠ 0 := by
    intro h
    rw [(shapes a b).2.2] at h
    rcases mul_eq_zero.mp h with h|h
    · subst b
      apply pow_ne_zero 2 ha
      unfold D at hd
      linear_combination hd
    · rw [← sub_eq_zero.mp h] at hd
      apply mul_ne_zero h3 (pow_ne_zero 2 ha)
      unfold D at hd
      linear_combination hd
  have h := (shapes a b).2.1
  rw [hd] at h
  have ne : L a b ≠ T a b := by
    intro e
    apply mul_ne_zero h3 nt
    unfold L T at e
    linear_combination e
  constructor
  · intro hl
    rw [hl] at h ne
    apply pow_ne_zero 2 (Ne.symm ne)
    linear_combination h
  · intro ht
    rw [ht] at h ne
    apply pow_ne_zero 2 ne
    linear_combination h

#print axioms coprime
#print axioms different_labels
#print axioms split_prime
#print axioms primitive
#print axioms isotropic
end ThreeCubesResearch.ICN.Sextic
