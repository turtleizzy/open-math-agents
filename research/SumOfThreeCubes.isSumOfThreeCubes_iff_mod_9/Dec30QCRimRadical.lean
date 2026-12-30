import Dec30QCRimLaws

/-! Rational recovery on a composite modulus using the actual integral value of a short observation. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Data (n t : ℤ) (q h : ℕ) (W X : Vec) : Prop where
  nn : n ≠ 0
  hn : Fit 2 h n
  ht : Fit 2 h t
  hw : Box 2 h W
  simple : Simple W
  level : cube X ≡ n [ZMOD (q:ℤ)^1]
  match_grad : Near q 1 (n • W) (t • Grad X)

theorem Data.tn (e : Data n t q h W X) (k : 2*h < j) (y : 2^j ≤ q) : t ≠ 0 := by
  intro z
  have u : n*W 0 ≡ t*X 0^2 [ZMOD (q:ℤ)^1] := e.match_grad 0
  rw [z,zero_mul,pow_one] at u
  exact mul_ne_zero e.nn (e.simple.nz 0)
    (zero (e.hn.mul (e.hw 0)) (by omega) y (Int.modEq_zero_iff_dvd.mp u))

theorem Data.one (e : Data n t q h W X) (ph : 0 < h) (k : 20*h < j) (y : 2^j ≤ q)
    (i : Fin 3) :
    ∃ D x : ℤ, D ≠ 0 ∧ Fit 2 (20*h) D ∧ Fit 2 (20*h) x ∧ x ≡ D*X i [ZMOD (q:ℤ)^1] := by
  have m : X i^3+X (i+1)^3+X (i+2)^3=cube X := by
    fin_cases i
    · rfl
    · change X 1^3+X 2^3+X 0^3=_
      unfold cube;ring
    · change X 2^3+X 0^3+X 1^3=_
      unfold cube;ring
  have z : X i^3+X (i+1)^3+X (i+2)^3 ≡ n [ZMOD (q:ℤ)^1] := m.symm ▸ e.level
  have a (r : Fin 3) : n*W r ≡ t*X r^2 [ZMOD (q:ℤ)^1] := e.match_grad r
  obtain ⟨num,den,tst⟩ := radical_size e.hn e.ht (e.hw i) (e.hw (i+1)) (e.hw (i+2)) ph
  obtain ⟨x0,y0⟩ := recovery z (a i) (a (i+1)) (a (i+2))
  have d : i ≠ i+1 := (by decide : ∀ i : Fin 3, i ≠ i+1) _
  have l : i ≠ i+2 := (by decide : ∀ i : Fin 3, i ≠ i+2) _
  have ne : component n t (W i) (W (i+1)) (W (i+2)) ≠ 0 := by
    intro w
    rw [w,zero_mul,zero_mul,zero_mul,pow_one] at y0
    exact test_ne e.nn (e.simple.ne _ _ d) (e.simple.ne _ _ l)
      (zero tst k y (Int.modEq_zero_iff_dvd.mp y0))
  exact ⟨_,_,mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) e.nn)
    (pow_ne_zero _ (e.tn (by omega) y))) (mul_ne_zero e.nn (e.simple.nz _))) ne,den,num,x0⟩

#print axioms Data.tn
#print axioms Data.one
end
end Rim

end ThreeCubesResearch.QC
