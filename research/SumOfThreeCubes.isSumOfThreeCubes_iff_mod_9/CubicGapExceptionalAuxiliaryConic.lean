import CubicGapExceptionalConicTest
import CubicGapExceptionalNullEliminant

/-! The auxiliary finite-field direction has an actual point of the moving
cubic where its retraction is defined. -/
namespace ThreeCubesResearch.CubicGapExceptionalAuxiliaryConic
open CubicGapExceptionalContraction CubicGapExceptionalConicTest CubicGapExceptionalNullEliminant Polynomial

theorem tested {K : Type*} [Field K] (a b c d k s x y : K) :
    exceptional a b c d k k s (k*y) x =
    k*test (-k*b) (-k*(3*a*k+2*c)) (-k*(2*b*k+3*d)) (-k*(c*k))
      (b*k^2+2*c*k*s+3*d*s^2) (k*(3*a*k^2+2*b*k*s+c*s^2)) x y 1 := by
  dsimp [exceptional,level,polar,test,cubic]; ring

theorem exists_point {K : Type} [Field K] [Fintype K] (a b c d k s w : K) (tw : (2:K)≠0)
    (ws : k=w^2) (wn : w≠0) (lev : level a b c d k s 1≠0)
    (ns : ¬IsSquare ((b*s+c)^2-(3*a*s+b)*(c*s+3*d)))
    (large : 8<Fintype.card K)
    (separate : ∀ (L : Type) [Field L] (f : K→+*L) (z : L),
      polar (f a) (f b) (f c) (f d) (f s) 1 1 z=0 → aux (f a) (f b) (f c) (f d) (f k) 1 z≠0) :
    ∃ x y : K, exceptional a b c d k x y s 1=0 ∧ exceptional a b c d k k s (k*y) x≠0 := by
  let A := 3*a*s+b
  let B := b*s+c
  let D := c*s+3*d
  let C₀ := level a b c d k s 1/k
  have kn : k≠0 := ws ▸ pow_ne_zero 2 wn
  have cn : C₀≠0 := div_ne_zero lev kn
  have det : A*D-B^2≠0 := by
    intro bad
    apply ns
    refine ⟨0,?_⟩
    change B^2-A*D=0*0; linear_combination -bad
  have dn : D≠0 := by
    intro bad; apply ns; exact ⟨B,by change B^2-A*D=B*B; rw [bad]; ring⟩
  have base : Q A B D w (s/w)=C₀ := by
    dsimp [Q,A,B,D,C₀,level,polar]
    rw [ws]; field_simp <;> ring
  let L := AlgebraicClosure K
  let f := algebraMap K L
  let H : L[X] := C (f A)+C (2*f B)*X+C (f D)*X^2
  have fd : f D≠0 := by simpa only [map_zero] using f.injective.ne dn
  have hd : H.degree=2 := by dsimp [H]; compute_degree!
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root H (by rw [hd]; decide)
  have root : Q (f A) (f B) (f D) 1 z=0 := by simpa [Q,H,IsRoot] using hz
  have pred := separate L f z (by simpa [Q,A,B,D,polar,map_ofNat] using root)
  let aa := -k*b
  let bb := -k*(3*a*k+2*c)
  let cc := -k*(2*b*k+3*d)
  let dd := -k*(c*k)
  let l := b*k^2+2*c*k*s+3*d*s^2
  let m := k*(3*a*k^2+2*b*k*s+c*s^2)
  have non : cubic (f aa) (f bb) (f cc) (f dd) 1 z≠0 := by
    have id : cubic (f aa) (f bb) (f cc) (f dd) 1 z=
      -(f k)*aux (f a) (f b) (f c) (f d) (f k) 1 z := by
      simp [aa,bb,cc,dd,coefficients,cubic,map_ofNat]; ring
    rw [id]
    exact mul_ne_zero (neg_ne_zero.mpr (by simpa only [map_zero] using f.injective.ne kn)) pred
  obtain ⟨x,y,on,regular⟩ := CubicGapExceptionalConicTest.avoid f A B D C₀ w (s/w) aa bb cc dd l m
    det cn tw base z root non large
  refine ⟨x,y,?_,?_⟩
  · dsimp [Q,A,B,D,C₀] at on
    dsimp [exceptional,polar]; simp only [mul_one,one_mul]
    field_simp at on
    dsimp [level,polar] at on ⊢; linear_combination on
  · rw [tested]; exact mul_ne_zero kn regular

#print axioms exists_point
end ThreeCubesResearch.CubicGapExceptionalAuxiliaryConic
