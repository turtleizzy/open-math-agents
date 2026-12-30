import Dec30QCRimDisplacement

/-! Each gradient minor has a cube divisible by the full modulus up to the center factors. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem minor (e : A-D • X=m • V) (d : ∀ i, (q:ℤ) ∣ v i-x*(X i)^2)
    (k : (q:ℤ) ∣ x*m^3*coeffs A) (i j : Fin 3) :
    (q:ℤ) ∣ coeffs A*(D^2*(A i^2*v j-A j^2*v i))^3 := by
  let t := A j^2*V i*(A i+D*X i)-A i^2*V j*(A j+D*X j)
  have p (u : Fin 3) : A u-D*X u=m*V u := congrFun e u
  have h (u : Fin 3) : v u ≡ x*(X u)^2 [ZMOD (q:ℤ)] := (Int.modEq_iff_dvd.mpr (d u)).symm
  have y : D^2*(A i^2*v j-A j^2*v i) ≡ x*m*t [ZMOD (q:ℤ)] := by
    have z := (((h j).mul_left (A i^2)).sub ((h i).mul_left (A j^2))).mul_left (D^2)
    convert z using 1
    unfold t
    linear_combination -x*A j^2*(A i+D*X i)*p i+x*A i^2*(A j+D*X j)*p j
  apply Int.modEq_zero_iff_dvd.mp
  refine ((y.pow 3).mul_left _).trans (Int.modEq_zero_iff_dvd.mpr ?_)
  rw [show coeffs A*(x*m*t)^3=x*m^3*coeffs A*(x^2*t^3) by ring]
  exact dvd_mul_of_dvd_left k _

theorem minors (a : cube A=n*D^3) (b : polar (A-D • X) A=0)
    (c : (q:ℤ) ∣ cube X-n) (g : dot (A-D • X) v=0) (l : Seven.parallel q v X)
    (i : Fin 3) : (q:ℤ) ∣ coeffs A*(D^2*cross (Grad A) v i)^3 := by
  obtain ⟨x,k,d⟩ := dot_mod l g
  obtain ⟨m,V,e,t⟩ := displacement a b c k
  fin_cases i
  · exact minor e d t 1 2
  · exact minor e d t 2 0
  exact minor e d t 0 1

#print axioms minor
#print axioms minors
end
end Rim

end ThreeCubesResearch.QC
