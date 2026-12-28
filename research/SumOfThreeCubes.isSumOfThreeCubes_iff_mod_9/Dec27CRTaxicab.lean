import Dec27CRTaxStep
import Dec27CRTaxSeeds

/-! Nested critical congruences at every admissible level.
The correction in the equality is the positive cube of the modulus
base. The coherent approximations therefore keep a nonzero error. -/
namespace ThreeCubesResearch.CubicReturn.Taxicab

variable {n H : ℤ} {L : ℕ → ℤ} {q : Seed}

/-- Signed fourth-coordinate base. -/
def m (X : Row) := -X.t

theorem iterated (g : q.OK) (hn : G q.V ≡ n [ZMOD 3*q.B])
    (H : ℤ) (lp : ∀ j, 0<L j) :
    ∃ A : ℕ → Row, ∀ j, G (A j)=n ∧ Short H (A j) ∧
      m (A j) < m (A (j+1)) ∧ Agree (L j*m (A j)^3) (A j) (A (j+1)) := by
  let P := {X : Row // q.Point n X ∧ Short H X}
  obtain ⟨X,p⟩ := Seed.first hn
  obtain ⟨Y,y,hy,_⟩ := g.extend p (by decide : (0:ℤ)<1) H
  let initial : P := ⟨Y,y,hy⟩
  have inc (j : ℕ) (Z : P) :
      ∃ U : P, m Z.val < m U.val ∧ Agree (L j*m Z.val^3) Z.val U.val := by
    have old : H < m Z.val := Z.property.2.1
    have pos : 0 < m Z.val := Z.property.2.2.1
    obtain ⟨U,u,hu,c⟩ := g.extend Z.property.1
      (mul_pos (lp j) (pow_pos pos 3)) (m Z.val)
    exact ⟨⟨U,u,old.trans hu.1,hu.2⟩,hu.1,c⟩
  choose next step using inc
  let path := Nat.rec (motive:=fun _ => P) initial next
  exact ⟨fun j => (path j).val,fun j =>
    ⟨g.level (path j).property.1,(path j).property.2,step j (path j)⟩⟩

theorem factor {u v l : ℤ} (hp : 0 < -u) (gt : -u < -v)
    (h : u ≡ v [ZMOD l*(-u)^3]) :
    ∃ d : ℤ, 1<d ∧ -v=(-u)*d ∧ d ≡ 1 [ZMOD l*(-u)^2] ∧ IsCoprime (-u) d := by
  obtain ⟨a,ha⟩ := h.dvd
  let d := 1-l*(-u)^2*a
  have e : -v=(-u)*d := by unfold d;linear_combination -ha
  refine ⟨d,?_,e,Int.modEq_iff_dvd.mpr ⟨a,by unfold d;ring⟩,⟨l*(-u)*a,1,?_⟩⟩
  · by_contra! le
    exact gt.not_ge (e.le.trans (mul_le_of_le_one_right hp.le le))
  · unfold d
    ring

/-- Every allowed level has nested congruences in the same signed region,
with the exact nonzero quotient one. The new factors avoid all primes
dividing the old modulus or the prescribed integer at that step. -/
theorem nested (h₄ : n%9≠4) (h₅ : n%9≠5) (H : ℤ) (lp : ∀ j, 0<L j) :
    ∃ x y z M : ℕ → ℤ, ∀ j : ℕ,
      x j^3+y j^3+z j^3=n+M j^3 ∧
      H<M j ∧ 0<M j ∧ M j<160*(-z j) ∧ -z j<x j ∧
      x j<y j ∧ 12*y j<11*M j ∧ M j<M (j+1) ∧ M j∣M (j+1) ∧
      x j ≡ x (j+1) [ZMOD L j*M j^3] ∧
      y j ≡ y (j+1) [ZMOD L j*M j^3] ∧
      z j ≡ z (j+1) [ZMOD L j*M j^3] ∧
      ∃ d : ℤ, 1<d ∧ M (j+1)=M j*d ∧ d ≡ 1 [ZMOD L j*M j^2] ∧ IsCoprime (M j) d := by
  obtain ⟨q,g,hn⟩ := covered n h₄ h₅
  obtain ⟨A,h⟩ := iterated g hn H lp
  refine ⟨fun j => (A j).x,fun j => (A j).y,fun j => (A j).z,fun j => m (A j),?_⟩
  intro j
  obtain ⟨eq,⟨lo,pos,le₁,le₂,le₃,le₄⟩,gt,hx,hy,hz,ht⟩ := h j
  obtain ⟨d,hd,ed,me,cop⟩ := factor pos gt ht
  refine ⟨?_,lo,pos,le₁,le₂,le₃,le₄,gt,⟨d,ed⟩,hx,hy,hz,d,hd,ed,me,cop⟩
  dsimp [m]
  unfold G at eq
  linear_combination eq

/-- In particular the strict side bound is below 0.92 times the
cube root of the modulus, at arbitrarily large moduli. -/
theorem critical (h₄ : n%9≠4) (h₅ : n%9≠5) (H : ℤ) :
    ∃ x y z M : ℤ, H<M ∧ 0<M ∧
      x^3+y^3+z^3 ≡ n [ZMOD M^3] ∧ x^3+y^3+z^3=n+M^3 ∧
      25 * |x|<23*M ∧ 25 * |y|<23*M ∧ 25 * |z|<23*M := by
  obtain ⟨x,y,z,M,h⟩ := nested (L:=fun _ => 1) h₄ h₅ H (fun _ => by decide)
  obtain ⟨e,lo,pos,le₁,le₂,le₃,le₄,_⟩ := h 0
  refine ⟨x 0,y 0,z 0,M 0,lo,pos,Int.modEq_iff_dvd.mpr ⟨-1,by omega⟩,e,?_⟩
  rw [abs_of_pos (by omega : 0<x 0),abs_of_pos (by omega : 0<y 0),
    abs_of_neg (by omega : z 0<0)]
  omega

#print axioms critical
#print axioms iterated
#print axioms factor
#print axioms nested
end ThreeCubesResearch.CubicReturn.Taxicab
