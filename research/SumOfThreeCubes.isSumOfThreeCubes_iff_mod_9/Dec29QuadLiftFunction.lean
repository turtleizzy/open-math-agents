import Dec29QuadLiftShape

/-! Polynomial dependence on the line parameter and on its residual gradient. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

variable {δ n D : ℤ} {A V : Vec}

theorem move_int (i : Fin 3) : Integral δ (fun t => move n D A t i) := by
  fin_cases i
  · exact (Integral.const (n*D^2)).add (Integral.var.mul (Integral.const (A 1^2)))
  · exact Integral.var.mul (Integral.const (-A 0^2))
  · exact Integral.const 0

theorem f_int : Integral δ (f n D A) :=
  ((((move_int 0).pow 3).add ((move_int 1).pow 3)).add
    ((move_int 2).pow 3)).sub (Integral.const (n*(A 0^2)^3))

theorem polar_int {P : ℤ → Vec} (U : Vec) (q : ∀ i, Integral δ (fun t => P t i)) :
    Integral δ (fun t => polar U (P t)) := by
  have e (i : Fin 3) := (Integral.const (U i)).mul ((q i).pow 2)
  exact ((e 0).add (e 1)).add (e 2)

theorem w_int : Integral δ (w n D A) :=
  (Integral.const (-3)).mul ((polar_int (P:=move n D A) A move_int).sub
    (Integral.const (n*D*(A 0^2)^2)))

theorem denom_int : Integral δ (denom n D A) :=
  (f_int.mul (Integral.const D)).add (w_int.mul (Integral.const (A 0^2)))

theorem point_int (i : Fin 3) : Integral δ (fun t => point n D A t i) :=
  (f_int.mul (Integral.const (A i))).add (w_int.mul (move_int i))

theorem gradient_int (U : Vec) : Integral δ (fun t => polar U (point n D A t)) :=
  polar_int (P:=point n D A) U point_int

#print axioms denom_int
#print axioms gradient_int

end ThreeCubesResearch.QuadLift
