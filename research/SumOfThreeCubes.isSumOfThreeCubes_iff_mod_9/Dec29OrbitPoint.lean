import Dec29OrbitGrid
import Dec29CycleRecover

/-! Reconstruction at every signed level. The third divisibility follows automatically. -/
namespace ThreeCubesResearch.FOrbit

open EisensteinResidual QuadraticAlgebra
structure Data (n : ℤ) (a b c : Eis) (L : ℤ) : Prop where
  iso : tr (a*b)+c.norm=0
  ne : step (a*b)≠0
  bal : (a.norm+tr (b*c))*L=step (offset a b c)-(a^2*c).im
  base : level L (a*b).re (mixed a b c)=n*step (a*b)^3
  fst : step (a*b)^2∣(coord a b c L).re
  snd : step (a*b)^2∣(coord a b c L).im

variable {a b c : Eis} {n L : ℤ}

private theorem clear {m u v w : ℤ} (ne : m≠0)
    (e : u^3+v^3+w^3=m^3*(n*m^3)) (i : m^2∣u) (j : m^2∣v) :
    ∃ x y z : ℤ, u=m^2*x ∧ v=m^2*y ∧ w=m^2*z ∧ n=x^3+y^3+z^3 := by
  obtain ⟨x,rfl⟩ := i
  obtain ⟨y,rfl⟩ := j
  have k : m^2 ∣ w := by
    apply (Int.pow_dvd_pow_iff (n:=3) (by decide)).mp
    exact ⟨n-x^3-y^3,by linear_combination e⟩
  obtain ⟨z,rfl⟩ := k
  refine ⟨x,y,z,rfl,rfl,rfl,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 6 ne)
  linear_combination -e

theorem Data.read (h : Data n a b c L) :
    ∃ x y z : ℤ, (coord a b c L).re=step (a*b)^2*x ∧
      (coord a b c L).im=step (a*b)^2*y ∧
      last L (a*b).re (mixed a b c)=step (a*b)^2*z ∧ n=x^3+y^3+z^3 := by
  have e := cubes a b c L h.iso h.ne h.bal
  rw [h.base] at e
  exact clear h.ne e h.fst h.snd

theorem Data.sound (h : Data n a b c L) : SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨x,y,z,_,_,_,e⟩ := h.read
  exact ⟨x,y,z,e⟩

theorem one (iso : tr (a*b)+c.norm=0) (unit : step (a*b)=1)
    (bal : (a.norm+tr (b*c))*L=step (offset a b c)-(a^2*c).im) :
    SumOfThreeCubes.IsSumOfThreeCubes (level L (a*b).re (mixed a b c)) := by
  apply Data.sound (a:=a) (b:=b) (c:=c) (L:=L)
  exact ⟨iso,by omega,bal,by simp [unit],by simp [unit],by simp [unit]⟩

#print axioms Data.read
#print axioms Data.sound
#print axioms one

end ThreeCubesResearch.FOrbit
