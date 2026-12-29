import Dec29QuadLiftCut

/-! Compatibility for any comparable pair of moduli. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

variable {n D t t' m d a b : ℤ} {A T T' : Vec} {q g B q' g' B' : ℕ}

theorem cancel (p : IsCoprime m d) (h : d*a ≡ d*b [ZMOD m]) : m∣b-a := by
  apply p.dvd_of_dvd_mul_left
  rw [mul_sub]
  exact h.dvd

structure Classes (n D : ℤ) (A : Vec) (g B : ℕ) (t : ℤ) (T : Vec) : Prop where
  good : Same g (D • T) A
  bad : Same B (denom n D A t • T) (point n D A t)

theorem Classes.compatible (x : Classes n D A g B t T) (y : Classes n D A g' B' t' T')
    (h : Good n D A) (c : Cut D q g B) (c' : Cut D q' g' B')
    (d : q∣q') (e : D∣t-1) (w : t ≡ t' [ZMOD B]) :
    ∀ i, (q:ℤ)∣T' i-T i := by
  obtain ⟨u,v⟩ := c.next c' d
  have f : denom n D A t ≡ denom n D A t' [ZMOD B] := (denom_int (δ:=disc D)).stable w
  have k (i : Fin 3) : point n D A t i ≡ point n D A t' i [ZMOD B] :=
    (point_int (δ:=disc D) i).stable w
  intro i
  rw [← c.int_eq]
  refine (c.bcop c.dg).symm.mul_dvd (cancel c.dg.symm ?_) (cancel (c.bcop (h.chord e).cop) ?_)
  · exact (x.good i).trans ((y.good i).of_dvd u).symm
  · exact (((x.bad i).trans (k i)).trans ((y.bad i).of_dvd v).symm).trans (f.symm.mul_right _)

#print axioms Classes.compatible

end ThreeCubesResearch.QuadLift
