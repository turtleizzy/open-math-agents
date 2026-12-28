import Dec27IDSameScale

/-! The two mixed marks and the integral output are collinear at n. -/
namespace ThreeCubesResearch.ID.Same
open HardQuadraticSecant (Mark On Aligned)

variable {a u b c j n x y z g l m : ℤ} {P Q R : Mark ℤ}

private theorem on_enlarge (hb : b≠0) (hg : g≠0) :
    On (n*b^3) (enlarge b g P) ↔ On n P := by
  unfold On enlarge
  constructor
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero hg hb))
    linear_combination h
  intro h
  linear_combination (g*b)^3*h

private theorem unalign (hb : b≠0) (hg : g≠0) (hl : l≠0) (hm : m≠0)
    (h : Aligned (enlarge b g P) (enlarge b l Q) (enlarge b m R)) :
    Aligned P Q R := by
  have hn := mul_ne_zero (mul_ne_zero hg hl) (pow_ne_zero 2 (mul_ne_zero hb hm))
  unfold Aligned enlarge at h
  unfold Aligned
  refine ⟨mul_left_cancel₀ hn ?_,mul_left_cancel₀ hn ?_,mul_left_cancel₀ hn ?_⟩
  · linear_combination h.1
  · linear_combination h.2.1
  · linear_combination h.2.2

private theorem align_first (b : ℤ) (h : Aligned P Q R) : Aligned (enlarge 1 b P) Q R := by
  unfold Aligned enlarge at *
  exact ⟨by linear_combination b*h.1,by linear_combination b*h.2.1,
    by linear_combination b*h.2.2⟩

theorem Scale.chord (h : Scale a u b c j n x y z) :
    On n (first a b c j) ∧ On n (second a u b c j n) ∧ On n (last x y z) ∧
      Aligned (first a b c j) (second a u b c j n) (last x y z) := by
  have hb2 := pow_ne_zero 2 h.bn
  have hbc := mul_ne_zero (pow_ne_zero 3 h.bn) (pow_ne_zero 3 h.cn)
  refine ⟨(on_enlarge h.bn one_ne_zero).mp ?_,(on_enlarge h.bn hb2).mp ?_,
    (on_enlarge h.bn hbc).mp ?_,unalign h.bn one_ne_zero hb2 hbc ?_⟩
  · rw [h.first_eq,←h.lev]
    have hi := (on_enlarge (by decide : (1:ℤ)≠0) h.bn).mpr
      (MixedResolventChord.input_on j (a*c) (b*c))
    simpa using hi
  · rw [h.second_eq,←h.lev]
    exact MixedResolventChord.companion_on _ _ _
  · rw [h.last_eq,←h.lev]
    exact MixedResolventChord.residual_on _ _ _
  rw [h.first_eq,h.second_eq,h.last_eq]
  exact align_first b (MixedResolventChord.aligned _ _ _)

theorem Scale.solution (h : Scale a u b c j n x y z) : x^3+y^3+z^3=n := by
  have he := h.chord.2.2.1
  unfold On last at he
  linear_combination he

#print axioms Scale.chord
#print axioms Scale.solution

end ThreeCubesResearch.ID.Same
