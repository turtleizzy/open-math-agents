import Dec27FourLevel

/-!
Lines on the affine cubic in four variables with constant third elementary
symmetric function. Use the three outputs opposite the root 0.
-/

noncomputable section
namespace ThreeCubesResearch.Cayley
open FourChords SumOfThreeCubes

def discRoot (x y z : ℚ) := x*y*z*(x-y)*(x-z)*(y-z)
def base (x y z l : ℚ) := -x*y*z*l
def side (x y z l m : ℚ) := x*(x-y)*(x-z)*(l-x*m)

set_option maxHeartbeats 1000000 in
theorem interpolation (x y z l m : ℚ) :
    triples (base x y z l) (side x y z l m) (side y z x l m) (side z x y l m) =
      (discRoot x y z)^2*m^3 := by
  unfold triples base side discRoot
  ring

def T (x y z l m : ℚ) :=
  -(base x y z l+side x y z l m+side y z x l m+side z x y l m)/2

def val (x y z l m : ℚ) := (T x y z l m+side x y z l m)/2

def first (x y z l m : ℚ) := (T x y z l m-base x y z l)/2

def third (x y z l m : ℚ) :=
  (2*(T x y z l m)^3+3*((discRoot x y z)^2*m^3)-(T x y z l m+base x y z l)^3)/8

theorem rotate (x y z l m : ℚ) : T y z x l m=T x y z l m := by
  unfold T base
  ring

private theorem power (a b c d r : ℚ) (h : a+b+c+d= -2*r) :
    ((r+b)/2)^3+((r+c)/2)^3+((r+d)/2)^3 =
    (2*r^3+3*triples a b c d-(r+a)^3)/8 := by
  have he : d= -2*r-a-b-c := by linear_combination h
  rw [he]
  unfold triples
  ring

theorem sums (x y z l m : ℚ) :
    val x y z l m+val y z x l m+val z x y l m=first x y z l m ∧
    (val x y z l m)^3+(val y z x l m)^3+(val z x y l m)^3=third x y z l m := by
  have h : base x y z l+side x y z l m+side y z x l m+side z x y l m =
      -2*T x y z l m := by unfold T;ring
  unfold val first third
  rw [rotate y z x,rotate x y z,←interpolation x y z l m]
  exact ⟨by linear_combination h/2,power _ _ _ _ _ h⟩

theorem sufficient {n s q : ℤ} {x y z l m : ℚ}
    (hs : first x y z l m=s)
    (hq : (val x y z l m)^2+(val y z x l m)^2+(val z x y l m)^2=q)
    (hn : third x y z l m=n) : IsSumOfThreeCubes n := by
  obtain ⟨e,f⟩ := sums x y z l m
  obtain ⟨a,b,c,ha,hb,hc⟩ := power_sums (e.trans hs) hq (f.trans hn)
  have g := f.trans hn
  rw [ha,hb,hc] at g
  exact ⟨a,b,c,by exact_mod_cast g.symm⟩

theorem opposite (x y z l m : ℚ) :
    val y z x l m+val z x y l m =
      x^2*((y+z-x)*l+(x-y)*(x-z)*m)/2 := by
  unfold val
  rw [rotate y z x,rotate x y z]
  unfold T side base
  ring

#print axioms interpolation
#print axioms sums
#print axioms sufficient

end ThreeCubesResearch.Cayley
