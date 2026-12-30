import Dec30SecInverse

/-! The exceptional fibers reduce to a rational square test. -/
namespace ThreeCubesResearch.SecantMap

set_option maxHeartbeats 780000

def disc (n m b s l : ℚ) :=
  (m+2*n-b*s)^2-2*b*((m+2*n)*s-6*b^2-3*m*l)

theorem square (n m b g s l : ℚ) :
    (2*b*g+(m+2*n-b*s))^2-disc n m b s l=2*b*eqL n m b g s l := by
  unfold disc eqL
  ring

theorem branch {n m b s l : ℚ} (hb : b≠0) (hs : s≠0)
    (hc : coeff n m b s=0) (hd : elim n m b s l=0) :
    (∃ g, Param n m b g s l) ↔ num n m b s l=0 ∧ ∃ d : ℚ, d^2=disc n m b s l := by
  constructor
  · rintro ⟨g,hp⟩
    refine ⟨by rw [(invert hp).2,hc];ring,2*b*g+(m+2*n-b*s),?_⟩
    exact sub_eq_zero.mp (by rw [square,(param_iff.mp hp).2.2,mul_zero])
  rintro ⟨hn,d,hd'⟩
  let g := (d-(m+2*n-b*s))/(2*b)
  have e : 2*b*g+(m+2*n-b*s)=d := by unfold g;field_simp;ring
  have hl : eqL n m b g s l=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (by norm_num : (2:ℚ)≠0) hb)
    rw [← square,e,hd',sub_self]
  have hw : eqS n m b g s=0 := by
    have h := linear n m b g s l
    rw [hn,hc,hl] at h
    linarith
  have hg : eqG n m b g=0 := by
    rw [eliminate n m b g s l,hl,hw] at hd
    apply (mul_eq_zero.mp ?_).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℚ)≠0) (pow_ne_zero 3 hb)) hs)
    linear_combination -hd
  exact ⟨g,param_iff.mpr ⟨hg,hw,hl⟩⟩

def Test (n m b s l : ℚ) : Prop :=
  if coeff n m b s=0 then
    num n m b s l=0 ∧ ∃ d : ℚ, d^2=disc n m b s l
  else b=0 → Param n m b (inverse n m b s l) s l

theorem inverse_iff {n m b s l : ℚ} (hn : n≠0) (hm : m+n≠0)
    (hs : s≠0) (ht : surface n m b s l=0) :
    (∃ g, Param n m b g s l) ↔ elim n m b s l=0 ∧ Test n m b s l := by
  have nz (hc : coeff n m b s=0) : b≠0 := by
    intro e
    rw [coeff,e] at hc
    simp [hn,hm] at hc
  constructor
  · rintro ⟨g,hp⟩
    refine ⟨(invert hp).1,?_⟩
    unfold Test
    split
    next hc => exact (branch (nz hc) hs hc (invert hp).1).mp ⟨g,hp⟩
    next hc => intro _; rwa [← unique hc hp]
  rintro ⟨hd,he⟩
  unfold Test at he
  split at he
  next hc => exact (branch (nz hc) hs hc hd).mpr he
  next hc =>
    by_cases hb : b=0
    · exact ⟨_,he hb⟩
    exact ⟨_,recover hb hs hc ht hd⟩

#print axioms inverse_iff

end ThreeCubesResearch.SecantMap
