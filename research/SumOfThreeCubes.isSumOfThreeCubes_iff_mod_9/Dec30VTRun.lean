import Dec30VTOutside

/-! Arbitrarily long runs of nontrivial rational classes on every fixed conic. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric PellGrid

set_option maxHeartbeats 1800000

variable {n : ℤ} {P : Test} (s : Seed n P)

def Clear (j : ℕ) := Trivial (point s j).a (point s j).b

theorem run (L J : ℕ) :
    ∃ a M : ℕ, J≤a ∧ 0<M ∧ ∀ j i : ℕ, i<L → ¬Clear s (a+M*j+i) := by
  induction L with
  | zero => exact ⟨J,1,le_rfl,by decide,by simp⟩
  | succ L ih =>
    obtain ⟨a,M,b,k,w⟩ := ih
    obtain ⟨p,t,v,g,z⟩ := outside s k (a+L)
    refine ⟨a+M*t,M*(p-1),by omega,Nat.mul_pos k (by omega),?_⟩
    intro j i h
    rcases lt_or_eq_of_le (show i≤L by omega) with r|r
    · rw [show a+M*t+M*(p-1)*j+i=a+M*(t+(p-1)*j)+i by ring]
      exact w _ _ r
    subst i
    rw [show a+M*t+M*(p-1)*j+L=(a+L+M*t)+(p-1)*(M*j) by ring]
    exact (z.add g (dvd_mul_right _ _)).excludes

theorem unique {j : ℕ} {A B C : ℤ} (l : A+B+C=n)
    (x : X n s.u s.v C=(s.walk j).1)
    (y : Y s.v A B=(s.walk j).2) :
    A=(point s j).a ∧ B=(point s j).b ∧ C=(point s j).c := by
  let g := point s j
  have c : C=g.c := by
    apply mul_left_cancel₀ s.signs.1.ne'
    have t := x.trans g.x.symm
    unfold X at t
    linarith only [t]
  have d : A-B=g.a-g.b := mul_left_cancel₀ s.pos.ne' (y.trans g.y.symm)
  change A=g.a ∧ B=g.b ∧ _
  exact ⟨by linarith only [l,c,d,g.mixed.row.level],
    by linarith only [l,c,d,g.mixed.row.level],c⟩

theorem start : (point s 0).a=s.a ∧ (point s 0).b=s.b ∧ (point s 0).c=s.c := by
  obtain ⟨a,b,c⟩ := unique s (j:=0) s.start.row.level rfl rfl
  exact ⟨a.symm,b.symm,c.symm⟩

theorem sphere (j : ℕ) :
    s.v^3*(point s j).a*(point s j).b=s.u^3*(point s j).c^2 := by
  let g := point s j
  have d : X n s.u s.v g.c^2-discr s.u s.v*Y s.v g.a g.b^2=4*s.v^3*s.u^3*n^2 := by
    rw [g.x,g.y]
    exact (s.orbit j).1
  rw [NX.Toric.norm s.u s.v g.mixed.row.level,add_eq_left] at d
  exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left
    (mul_ne_zero (by decide) s.signs.1.ne'))

theorem frame (j : ℕ) : s.v*(point s j).d=s.u*(point s j).c := by
  let g := point s j
  apply (show Odd 3 by decide).strictMono_pow.injective
  change (s.v*g.d)^3=(s.u*g.c)^3
  have z : s.v^3*g.a*g.b=s.u^3*g.c^2 := sphere s j
  rw [mul_pow,mul_pow,←g.mixed.row.cube]
  linear_combination g.c*z

#print axioms run
#print axioms frame

end ThreeCubesResearch.VT.Index
