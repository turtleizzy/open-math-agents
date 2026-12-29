import Dec29StrideVector
import Dec29StrideGrain

/-! The restricted cubic and its two derivatives on a plane of step vectors. -/
namespace ThreeCubesResearch.Stride

open Polynomial

noncomputable def col (u a : Vec) (i : Fin 3) : ℤ[X] := C (u i)+C (a i)*X
noncomputable def first (u a b : Vec) : ℤ[X] :=
  C (b 0)^2*col u a 0+C (b 1)^2*col u a 1+C (b 2)^2*col u a 2
noncomputable def second (u a b : Vec) : ℤ[X] :=
  C (b 0)*col u a 0^2+C (b 1)*col u a 1^2+C (b 2)*col u a 2^2
noncomputable def base (u a : Vec) (n : ℤ) : ℤ[X] :=
  col u a 0^3+col u a 1^3+col u a 2^3-C n

variable {H : ℕ} {u a b : Vec} {n : ℤ}

theorem col_grain (hu : Width H u) (ha : Width H a) (i : Fin 3) :
    Grain (H+2) 1 (col u a i) :=
  ((Grain.const (hu i)).add ((Grain.const (ha i)).mul Grain.var)).mono (by omega) (by decide)

theorem first_grain (hu : Width H u) (ha : Width H a) (hb : Width H b) :
    Grain (4*H+12) 3 (first u a b) := by
  have q (i : Fin 3) := (Grain.const (hb i)).sq.mul (col_grain hu ha i)
  exact (((q 0).add (q 1)).add (q 2)).mono (by omega) (by decide)

theorem second_grain (hu : Width H u) (ha : Width H a) (hb : Width H b) :
    Grain (4*H+12) 3 (second u a b) := by
  have q (i : Fin 3) := (Grain.const (hb i)).mul (col_grain hu ha i).sq
  exact (((q 0).add (q 1)).add (q 2)).mono (by omega) (by decide)

theorem base_grain (hu : Width H u) (ha : Width H a) (hn : Bits H n) :
    Grain (4*H+12) 3 (base u a n) := by
  have q (i : Fin 3) := (col_grain hu ha i).cube
  exact ((((q 0).add (q 1)).add (q 2)).sub (Grain.const hn)).mono (by omega) (by decide)

theorem in_plane (u a b : Vec) (n A t : ℤ) :
    cube (u+A • a+t • b)-n =
      cube b*t^3+3*(first u a b).eval A*t^2+3*(second u a b).eval A*t+(base u a n).eval A := by
  simp [cube,col,base,first,second]
  ring

theorem along (u a b : Vec) (A t : ℤ) :
    polar b (u+A • a+t • b) =
      cube b*t^2+2*(first u a b).eval A*t+(second u a b).eval A := by
  simp [polar,cube,col,first,second]
  ring

theorem across (u a b : Vec) (n A t : ℤ) :
    3*polar a (u+A • a+t • b) =
      3*(derivative (first u a b)).eval A*t^2+3*(derivative (second u a b)).eval A*t+
      (derivative (base u a n)).eval A := by
  simp [polar,col,first,second,base,derivative_pow]
  ring

#print axioms first_grain
#print axioms base_grain
#print axioms across

end ThreeCubesResearch.Stride
