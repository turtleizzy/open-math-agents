import Dec27PencilHessian
import Dec27FactorLattice

/-! For an admissible row of the pencil, one rational direction suffices.
Both null directions have explicit formulas on an exact row. -/
namespace ThreeCubesResearch.QuarticPencil

variable {n U y k s : ℤ}

theorem factors (x y z p q : ℤ) :
    quad (x^3+y^3+z^3) (x+z) y (x^2-x*z+z^2) (x+y) p q =
    (p*FactorLattice.A (x+y) z x+q*FactorLattice.B (x+y) z x)*
      (p*z+q*(x+y-2*z)) := by
  unfold quad A B C FactorLattice.A FactorLattice.B
  ring

theorem split (hr : Row n U y k s) (hw : IsSquare (value n U y k s)) (p q : ℤ) :
    let x := s-y
    let z := U+y-s
    quad n U y k s p q =
      (p*FactorLattice.A s z x+q*FactorLattice.B s z x)*(p*z+q*(s-2*z)) := by
  obtain ⟨hn,he,hu,hy,hx,hs,hk⟩ := hr
  have h := (criterion he hn hu hy hs (by omega)).mpr ⟨hk,hw⟩
  have h1 : (s-y)+(U+y-s)=U := by ring
  have h2 : (s-y)+y=s := by ring
  have h3 : (s-y)^2-(s-y)*(U+y-s)+(U+y-s)^2=k := by
    apply mul_left_cancel₀ hu.ne'
    linear_combination h + he
  have hf := factors (s-y) y (U+y-s) p q
  rw [h,h1,h2,h3] at hf
  exact hf

theorem square_iff_root (hr : Row n U y k s) :
    IsSquare (value n U y k s) ↔ root n U y k s := by
  constructor
  · intro hw
    let z := U+y-s
    refine ⟨2*z-s,z,?_,?_⟩
    · have hs : 0 < s := by linarith only [hr.2.2.2.2.2.1,sq_nonneg n]
      omega
    · rw [split hr hw]
      dsimp [z]
      ring
  · exact fun h => h.square hr.2.1

def Balance (n U y s p q : ℤ) : Prop :=
  s*(U*q-p*y)*(p*(U*s-2*U*y+y^2)-q*(U^2-2*U*y+3*y^2)) =
    n*(U*(p-2*q)*(p+q)-s*p*(p-3*q))

theorem balanced (hr : Row n U y k s) :
    IsSquare (value n U y k s) ↔
      ∃ p q, (p≠0 ∨ q≠0) ∧ Balance n U y s p q := by
  rw [square_iff_root hr]
  unfold root Balance
  refine exists_congr fun p => exists_congr fun q => and_congr_right fun _ => ?_
  have h := product hr.2.1 s p q
  constructor
  · intro he
    rw [he,mul_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  · intro he
    rw [he,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left hr.2.2.1.ne'

#print axioms split
#print axioms balanced

end ThreeCubesResearch.QuarticPencil
