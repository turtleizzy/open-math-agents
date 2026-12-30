import Dec29ICNHesse
import Dec29ICNRankThreePrime

/-! Every prime dividing the coefficient has two different cube labels. -/

namespace ThreeCubesResearch.ICN.Hesse

variable {K : Type*} [Field K]

theorem coprime {n a b c : K}
    (h : Y n a b c ≠ 0 ∨ Z n a b c ≠ 0) :
    (Z n a b c = 0 → A n a b c ≠ 0) ∧
    (Y n a b c = 0 → B n a b c ≠ 0) := by
  obtain ⟨e,f⟩ := minor n a b c
  constructor
  · intro hz ha
    apply pow_ne_zero 2 (h.resolve_right (not_not.mpr hz))
    rw [hz,ha] at e
    linear_combination -e
  · intro hy hb
    apply pow_ne_zero 2 (h.resolve_left (not_not.mpr hy))
    rw [hy,hb] at f
    linear_combination -f

theorem different_labels {n a b c : K} (hn : n ≠ 0) (h3 : (3:K) ≠ 0)
    (h : Y n a b c ≠ 0 ∨ Z n a b c ≠ 0) (hm : M n a b c = 0) :
    Y n a b c ≠ 0 ∧ Z n a b c ≠ 0 ∧
    (A n a b c/Z n a b c)^3 = n ∧
    (B n a b c/Y n a b c)^3 = n ∧
    A n a b c/Z n a b c ≠ B n a b c/Y n a b c := by
  obtain ⟨ha,hb⟩ := coprime h
  obtain ⟨e,f⟩ := marks n a b c
  rw [hm,add_zero] at e f
  have hy : Y n a b c ≠ 0 := by
    intro hy
    apply pow_ne_zero 3 (hb hy)
    rw [f,hy]
    ring
  have hz : Z n a b c ≠ 0 := by
    intro hz
    apply pow_ne_zero 3 (ha hz)
    rw [e,hz]
    ring
  refine ⟨hy,hz,?_,?_,?_⟩
  · rw [div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero 3 hz)]
  · rw [div_pow,f,mul_div_cancel_right₀ _ (pow_ne_zero 3 hy)]
  intro eq
  have hb₀ : B n a b c ≠ 0 := by
    intro h₀
    apply mul_ne_zero hn (pow_ne_zero 3 hy)
    rw [← f,h₀]
    ring
  have eq' := (div_eq_div_iff hz hy).mp eq
  have d := eisenstein n a b c
  dsimp only at d
  rw [eq',hm,mul_zero] at d
  apply mul_ne_zero h3 (pow_ne_zero 2 (mul_ne_zero hb₀ hz))
  linear_combination d

theorem split_prime {p : ℕ} [Fact p.Prime] {n a b c : ZMod p}
    (hn : n ≠ 0) (h3 : (3:ZMod p) ≠ 0)
    (h : Y n a b c ≠ 0 ∨ Z n a b c ≠ 0) (hm : M n a b c = 0) :
    p%3 ≠ 2 ∧ ∃ x : ZMod p, x^3=n := by
  obtain ⟨_,_,ex,ey,hxy⟩ := different_labels hn h3 h hm
  exact ⟨fun hp => hxy (Line.RankThree.cube_injective hp (ex.trans ey.symm)),_,ex⟩

theorem sieve {n a b c : K} (h3 : (3:K) ≠ 0) (hn : n ≠ 0)
    (hc : c = 0 → norm a b ≠ 0)
    (hb : b = 0 → a*(n*a^3-c^3) ≠ 0) :
    Y n a b c ≠ 0 ∨ Z n a b c ≠ 0 := by
  by_cases ec : c = 0
  · left
    have hd := hc ec
    rw [ec,Y,show (0:K)^3=0 by ring,mul_zero,sub_zero]
    exact mul_ne_zero hn (pow_ne_zero 2 hd)
  by_cases eb : b = 0
  · left
    rw [eb,(zero_second n a c).1]
    exact hb eb
  by_cases ey : Y n a b c = 0
  · right
    intro ez
    have e := (recover_shape n a b c).1
    rw [ey,ez,sub_zero] at e
    exact mul_ne_zero (mul_ne_zero h3 eb) (pow_ne_zero 3 ec) e.symm
  exact Or.inl ey

#print axioms coprime
#print axioms different_labels
#print axioms split_prime
#print axioms sieve

end ThreeCubesResearch.ICN.Hesse
