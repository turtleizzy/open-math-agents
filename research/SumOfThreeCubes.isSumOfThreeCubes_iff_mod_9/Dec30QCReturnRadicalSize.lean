import Dec30QCReturnRadical

/-! Pairwise distinct scaled gradient coordinates give a nonvanishing denominator uniformly at high precision. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem test_ne (nn : n ≠ 0) (a : x ≠ y) (b : x ≠ z) : test n x y z ≠ 0 := by
  have y (t : ℤ) (h : x ≠ t) : (n*x)^3-(n*t)^3 ≠ 0 :=
    sub_ne_zero.mpr fun e => h (mul_left_cancel₀ nn ((show Odd 3 from ⟨1,rfl⟩).pow_injective e))
  exact mul_ne_zero (mul_ne_zero (by decide) (y _ a)) (y _ b)

theorem radical_size (a : Fit p h n) (b : Fit p h t) (r : Fit p h x) (s : Fit p h y)
    (f : Fit p h z) (hh : 0 < h) :
    Fit p (20*h) (numerator n t x y z) ∧ Fit p (20*h) (denominator n t x y z) ∧
      Fit p (20*h) (test n x y z) := by
  have u := (a.mul r).pow 3
  have v := (a.mul s).pow 3
  have w := (a.mul f).pow 3
  have c : Fit p (6*h+3) (component n t x y z) :=
    (((((a.pow 2).mul (b.pow 3)).add u).sub v).sub w).mono (by omega)
  have k := Fit.lit a.prime (show |(4:ℤ)| ≤ 16 by decide)
  have l := Fit.lit a.prime (show |(2:ℤ)| ≤ 16 by decide)
  have e := (((k.mul (a.pow 2)).mul (b.pow 3)).mul u)
  refine ⟨?_,?_,?_⟩
  · exact (((c.pow 2).add e).sub ((k.mul v).mul w)).mono (by omega)
  · exact ((((k.mul a).mul (b.pow 2)).mul (a.mul r)).mul c).mono (by omega)
  · exact ((l.mul (u.sub v)).mul (u.sub w)).mono (by omega)

theorem recover_single {v : ℤ} (a : Fit p h n) (b : Fit p h t) (r : Fit p h x)
    (s : Fit p h y) (f : Fit p h z) (hh : 0 < h) (hi : 20*h < i)
    (nn : n ≠ 0) (nt : t ≠ 0) (nx : x ≠ 0) (d : x ≠ y) (l : x ≠ z)
    (e : u^3+v^3+w^3 ≡ n [ZMOD (p:ℤ)^i]) (a0 : n*x ≡ t*u^2 [ZMOD (p:ℤ)^i])
    (a1 : n*y ≡ t*v^2 [ZMOD (p:ℤ)^i]) (a2 : n*z ≡ t*w^2 [ZMOD (p:ℤ)^i]) :
    ∃ D X : ℤ, D ≠ 0 ∧ Fit p (20*h) D ∧ Fit p (20*h) X ∧ X ≡ D*u [ZMOD (p:ℤ)^i] := by
  obtain ⟨num,den,j⟩ := radical_size a b r s f hh
  obtain ⟨x0,y0⟩ := recovery e a0 a1 a2
  have ne : component n t x y z ≠ 0 := by
    intro q
    rw [q,zero_mul,zero_mul,zero_mul] at y0
    exact test_ne nn d l (j.cut hi (Int.modEq_zero_iff_dvd.mp y0))
  exact ⟨_,_,mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) nn)
    (pow_ne_zero _ nt)) (mul_ne_zero nn nx)) ne,den,num,x0⟩

#print axioms recover_single

end
end Return

end ThreeCubesResearch.QC
