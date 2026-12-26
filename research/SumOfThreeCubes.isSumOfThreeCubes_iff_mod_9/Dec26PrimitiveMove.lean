import Dec26PrimitiveShear
import Dec26GridNonzero

/-! An integral shear keeps the first column and determinant.
Cramer's rule corrects the constant term without changing the
prescribed residue of the third coordinate. -/
namespace ThreeCubesResearch.PrimitiveLift
open NormGrid

variable {n L z x y a b c d m t : ℤ}

theorem obs_nonzero (hn : ¬∃ r : ℤ, r^3=n) (hl : L≠0) (A δ : ℤ) :
    obstruction n L A δ ≠ 0 := by
  let B : Vec ℤ := ⟨-4*L^2,-27*δ^2*n,27*A^2⟩
  have h : B.r ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero 2 hl)
  let V : Vec EisensteinResidual.Eis := ⟨B.r,B.s,B.t⟩
  have hV : V.r≠0 := by
    change (B.r:EisensteinResidual.Eis)≠0
    exact_mod_cast h
  intro he
  apply nonvanishing hn (B:=V) (.inl hV)
  have e := congrArg (fun y : ℤ => (y:EisensteinResidual.Eis)) (show N n B=0 from he)
  unfold V N
  unfold N at e
  push_cast at e
  exact e

private theorem qq {u v s r : ℤ} (hu : u ≡ s [ZMOD m]) (hv : v ≡ r [ZMOD m]) :
    q u v ≡ q s r [ZMOD m] := NormLift.form_congr hu hv

private theorem dd {u v s r : ℤ} (hu : u ≡ s [ZMOD m]) (hv : v ≡ r [ZMOD m]) :
    dot a b u v ≡ dot a b s r [ZMOD m] := NormLift.bil_congr (.refl a) (.refl b) hu hv

private theorem correct {C D : ℤ} (hg : a*D-b*C=a*d-b*c)
    (e : dot x y a b+n*q C D ≡ L [ZMOD 3*m*(a*d-b*c)])
    (f : dot x y C D+q a b ≡ 0 [ZMOD 3*m*(a*d-b*c)]) :
    ∃ X Y, dot X Y a b+n*q C D=L ∧ dot X Y C D+q a b=0 ∧
      x ≡ X [ZMOD m] ∧ y ≡ Y [ZMOD m] := by
  obtain ⟨i,hi⟩ := Int.modEq_iff_dvd.mp e
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp f
  let s := (2*D-C)*i-(2*b-a)*j
  let u := (2*a-b)*j-(2*C-D)*i
  refine ⟨x+m*s,y+m*u,?_,?_,Int.modEq_iff_dvd.mpr ⟨s,by ring⟩,
    Int.modEq_iff_dvd.mpr ⟨u,by ring⟩⟩
  · unfold dot at hi ⊢
    dsimp [s,u]
    linear_combination -hi+3*m*i*hg
  · unfold dot at hj ⊢
    dsimp [s,u]
    linear_combination -hj+3*m*j*hg

theorem move (f : Data n L z x y a b c d) (ht : 3*(m*L)*(a*d-b*c) ∣ t) :
    ∃ w X Y, Data n L w X Y a b (c+t*a) (d+t*b) ∧ z ≡ w [ZMOD m] := by
  let M := 3*(m*L)*(a*d-b*c)
  have hc : c+t*a ≡ c [ZMOD M] := by
    simpa using ((Int.ModEq.refl c (n:=M)).add ((Int.modEq_zero_iff_dvd.mpr ht).mul_right a))
  have hd : d+t*b ≡ d [ZMOD M] := by
    simpa using ((Int.ModEq.refl d (n:=M)).add ((Int.modEq_zero_iff_dvd.mpr ht).mul_right b))
  have er : dot x y a b+n*q (c+t*a) (d+t*b) ≡ L [ZMOD M] :=
    ((Int.ModEq.refl (dot x y a b)).add ((qq hc hd).mul_left n)).trans (by rw [f.first])
  have et : dot x y (c+t*a) (d+t*b)+q a b ≡ 0 [ZMOD M] :=
    ((dd (a:=x) (b:=y) hc hd).add (Int.ModEq.refl (q a b))).trans (by rw [f.second])
  obtain ⟨X,Y,r,s,hx,hy⟩ := correct (by ring) er et
  have hm : m*L ∣ M := ⟨3*(a*d-b*c),by dsimp [M];ring⟩
  have h := (qq hx hy).add ((dd (a:=a) (b:=b) (hc.of_dvd hm).symm (hd.of_dvd hm).symm).mul_left n)
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  refine ⟨z-m*k,X,Y,⟨?_,r,s⟩,Int.modEq_iff_dvd.mpr ⟨-k,by ring⟩⟩
  linear_combination hk+f.base

#print axioms obs_nonzero
#print axioms move
end ThreeCubesResearch.PrimitiveLift
