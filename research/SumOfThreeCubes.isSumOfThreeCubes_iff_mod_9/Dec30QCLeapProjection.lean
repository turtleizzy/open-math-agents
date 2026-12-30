import Dec30QCLeapSquare

/-! A square bound on each minor under exact contact with the rational center. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem project (a : cube A=n*D^3) (b : polar (A-D • X) A=0)
    (c : (q:ℤ)^2 ∣ cube X-n) (g : dot (A-D • X) v=0) (l : Seven.parallel q v X) :
    ∃ m V x, A-D • X=m • V ∧ (∀ i, (q:ℤ) ∣ v i-x*(X i)^2) ∧ (q:ℤ) ∣ x*m^2*coeffs A := by
  by_cases z : A-D • X=0
  · obtain ⟨x,w⟩ := l
    exact ⟨0,0,x,by rw [z,zero_smul],w,by simp⟩
  obtain ⟨m,V,R,p,w,r⟩ := MeshSharp.primitive z
  have y : polar V A=0 := by
    apply (mul_eq_zero.mp (show m*polar V A=0 from ?_)).resolve_left p.ne'
    rw [w] at b
    simp only [polar,Pi.smul_apply,smul_eq_mul] at b ⊢
    linear_combination b
  rw [w,swap_dot,MeshContact.dot_scale,swap_dot] at g
  obtain ⟨x,k,d⟩ := dot_mod l ((mul_eq_zero.mp g).resolve_left p.ne')
  obtain ⟨u,t⟩ := square_data a y w c k
  exact ⟨m,V,x,w,d,primitive_remove r y u t⟩

theorem square_minor (e : A-D • X=m • V) (d : ∀ i, (q:ℤ) ∣ v i-x*(X i)^2)
    (k : (q:ℤ) ∣ x*m^2*coeffs A) (i j : Fin 3) :
    (q:ℤ) ∣ coeffs A*(D^2*(A i^2*v j-A j^2*v i))^2 := by
  let t := A j^2*V i*(A i+D*X i)-A i^2*V j*(A j+D*X j)
  have p (u : Fin 3) : A u-D*X u=m*V u := congrFun e u
  have h (u : Fin 3) : v u ≡ x*(X u)^2 [ZMOD (q:ℤ)] := (Int.modEq_iff_dvd.mpr (d u)).symm
  have y : D^2*(A i^2*v j-A j^2*v i) ≡ x*m*t [ZMOD (q:ℤ)] := by
    have z := (((h j).mul_left (A i^2)).sub ((h i).mul_left (A j^2))).mul_left (D^2)
    convert z using 1
    unfold t
    linear_combination -x*A j^2*(A i+D*X i)*p i+x*A i^2*(A j+D*X j)*p j
  apply Int.modEq_zero_iff_dvd.mp
  refine ((y.pow 2).mul_left _).trans (Int.modEq_zero_iff_dvd.mpr ?_)
  rw [show coeffs A*(x*m*t)^2=x*m^2*coeffs A*(x*t^2) by ring]
  exact dvd_mul_of_dvd_left k _


theorem square_minors (a : cube A=n*D^3) (b : polar (A-D • X) A=0)
    (c : (q:ℤ)^2 ∣ cube X-n) (g : dot (A-D • X) v=0) (l : Seven.parallel q v X)
    (i : Fin 3) : (q:ℤ) ∣ coeffs A*(D^2*cross (Grad A) v i)^2 := by
  obtain ⟨m,V,x,e,d,t⟩ := project a b c g l
  fin_cases i
  · exact square_minor e d t 1 2
  · exact square_minor e d t 2 0
  exact square_minor e d t 0 1

#print axioms project
#print axioms square_minor
#print axioms square_minors
end
end Leap

end ThreeCubesResearch.QC
