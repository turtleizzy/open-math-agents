import Dec27PencilAll

/-! The discriminant condition is equivalent to a rational root of a binary quadratic. -/
namespace ThreeCubesResearch.QuarticPencil

def A (n y k s : ℤ) := n+s*(s*y-k-2*y^2)
def B (n U y k s : ℤ) := -n+s*(U*y-U*s+3*k+y^2)
def C (n U y s : ℤ) := -2*n+s*(U^2-2*U*y+3*y^2)
def quad (n U y k s p q : ℤ) :=
  A n y k s*p^2+B n U y k s*p*q+C n U y s*q^2
def root (n U y k s : ℤ) : Prop :=
  ∃ p q : ℤ, (p≠0 ∨ q≠0) ∧ quad n U y k s p q=0

variable {n U y k s : ℤ}

theorem hessian (hn : n=U*k+y^3) (s p q : ℤ) :
    let a := s*k
    let b := s*y^2-n
    let c := n-s*U*y
    let d := s*U^2-3*n
    (b^2-a*c)*p^2+(b*c-a*d)*p*q+(c^2-b*d)*q^2 = n*quad n U y k s p q := by
  rw [hn]
  dsimp only
  unfold quad A B C
  ring

theorem product (hn : n=U*k+y^3) (s p q : ℤ) :
    U*quad n U y k s p q =
      n*(U*(p-2*q)*(p+q)-s*p*(p-3*q))
      -s*(U*q-p*y)*(p*(U*s-2*U*y+y^2)-q*(U^2-2*U*y+3*y^2)) := by
  rw [hn]
  unfold quad A B C
  ring

theorem det (hn : n=U*k+y^3) (s : ℤ) :
    B n U y k s^2-4*A n y k s*C n U y s=value n U y k s := by
  rw [hn]
  unfold A B C value H L
  ring

theorem square_of_root {a b c p q : ℤ} (hp : p≠0 ∨ q≠0)
    (h : a*p^2+b*p*q+c*q^2=0) : IsSquare (b^2-4*a*c) := by
  by_cases hq : q=0
  · subst q
    have hp' : p≠0 := hp.resolve_right (by simp)
    have ha : a=0 := (mul_eq_zero.mp (show a*p^2=0 by simpa using h)).resolve_right
      (pow_ne_zero 2 hp')
    exact ⟨b,by rw [ha]; ring⟩
  have hh : (2*a*p+b*q)^2=q^2*(b^2-4*a*c) := by linear_combination 4*a*h
  obtain ⟨m,hm⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show q^2 ∣ (2*a*p+b*q)^2 from ⟨_,hh⟩)
  refine ⟨m,?_⟩
  rw [hm,mul_pow] at hh
  exact (mul_left_cancel₀ (pow_ne_zero 2 hq) hh.symm).trans (sq m)

theorem root.square (h : root n U y k s) (hn : n=U*k+y^3) :
    IsSquare (value n U y k s) := by
  obtain ⟨p,q,hp,hq⟩ := h
  rw [←det hn]
  exact square_of_root hp hq

#print axioms hessian
#print axioms product
#print axioms root.square

end ThreeCubesResearch.QuarticPencil
