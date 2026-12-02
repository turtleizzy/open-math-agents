import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The integral coordinate content on the P29 tangent chart is uniformly bounded.
Explicit quartic identities certify the bound for primitive parameters. -/
namespace ThreeCubesResearch.Chart29Content

def F (a b c d u v : ℤ) := a*u^3+b*u^2*v+c*u*v^2+d*v^3
def X := F (813905) (-1945452) (2555262) (-851278)
def Y := F (-650167) (635448) (492282) (-745250)
def Z := F (416042) (-2047248) (1299738) (-804972)
def D := F (143425) (-586122) (456452) (-238800)
def K : ℤ := 79043568365494784314

private theorem first (u v : ℤ) : K*u^4 =
    ((114242227064871)*u+(-53505670406181)*v)*X u v+
    ((-51285418674665)*u+(-42448326860637)*v)*Y u v+
    ((-107559929855288)*u+(90751397053744)*v)*Z u v+
    ((-17663516962428)*u+(17296826196718)*v)*D u v := by
  unfold K X Y Z D F
  ring

private theorem last (u v : ℤ) : K*v^4 =
    ((-62589160161144)*u+(51833543953620)*v)*X u v+
    ((-41377480744090)*u+(-42209256516551)*v)*Y u v+
    ((54839241159295)*u+(-107555266950167)*v)*Z u v+
    ((8533591128588)*u+(-21494544509527)*v)*D u v := by
  unfold K X Y Z D F
  ring

/-- Every common divisor of coordinates at a primitive input divides K. -/
theorem bound {u v k : ℤ} (cop : IsCoprime u v) (hx : k∣X u v) (hy : k∣Y u v)
    (hz : k∣Z u v) (hd : k∣D u v) : k∣K := by
  have h {x y z d : ℤ} : k∣x*X u v+y*Y u v+z*Z u v+d*D u v :=
    dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _))
      (dvd_mul_of_dvd_right hz _)) (dvd_mul_of_dvd_right hd _)
  have hu : k∣K*u^4 := (first u v) ▸ h
  have hv : k∣K*v^4 := (last u v) ▸ h
  obtain ⟨a,b,e⟩ := (cop.pow_left (m:=4)).pow_right (n:=4)
  obtain ⟨s,hs⟩ := hu
  obtain ⟨t,ht⟩ := hv
  exact ⟨a*s+b*t,by linear_combination a*hs+b*ht-K*e⟩

theorem surface (u v : ℤ) : X u v^3+Y u v^3+Z u v^3=114*(D u v)^3 := by
  unfold X Y Z D F
  ring

#print axioms bound
#print axioms surface
end ThreeCubesResearch.Chart29Content
