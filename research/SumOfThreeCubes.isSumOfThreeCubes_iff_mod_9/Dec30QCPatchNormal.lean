import Mathlib
import Dec30AxesPair
import Dec29FXMeshFamily

/-! A primitive center gives an integral combination of its coordinate squares equal to the level. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ r g h : ℕ}

theorem normal (a : Axes.Reduced D A) (e : cube A=n*D^3) (nz : A 0 ≠ 0) :
    ∃ V : Vec, dot V (Grad A)=n := by
  have ne : Grad A ≠ 0 := fun h => (pow_ne_zero 2 nz) (congrFun h 0)
  obtain ⟨m,N,U,_,h,y⟩ := MeshSharp.primitive ne
  have w (i : Fin 3) : m ∣ A i^2 := ⟨N i,congrFun h i⟩
  have co : IsCoprime m D := by
    rw [Int.isCoprime_iff_nat_coprime]
    apply Nat.coprime_of_dvd'
    intro p hp k v
    obtain ⟨i,b⟩ := a p hp (Int.natCast_dvd.mpr v)
    exact (b ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
      ((Int.natCast_dvd.mpr k).trans (w i)))).elim
  have d : m ∣ n := by
    apply co.pow_right.dvd_of_dvd_mul_right (z:=D^3)
    rw [← e,show cube A=dot A (Grad A) by simp [cube,dot,Grad]; ring]
    exact Seven.dot_dvd _ w
  obtain ⟨k,rfl⟩ := d
  refine ⟨k • U,?_⟩
  rw [h,MeshContact.dot_scale]
  simp only [dot,Pi.smul_apply,smul_eq_mul] at y ⊢
  linear_combination k*m*y

def gap (A v : Vec) (i : Fin 3) : ℤ := A 0^2*v i-v 0*A i^2

theorem gap_rel (a : ∀ i, gap A v i=0) (nz : A 0 ≠ 0) (i j : Fin 3) :
    v i*A j^2-v j*A i^2=0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  unfold gap at a
  linear_combination A j^2*a i-A i^2*a j

theorem gap_zero (a : ∀ i, gap A v i=0) (w : ∀ i, (B:ℤ) ∣ n*v i)
    (e : dot V (Grad A)=n) (z : 0 < B) (nz : A 0 ≠ 0)
    (nn : n ≠ 0) (h : 2*n^2*|v 0| ≤ A 0^2*B) : v=0 := by
  have d : A 0^2*(B:ℤ) ∣ n^2*v 0 := by
    have u : (B:ℤ) ∣ dot V (n • v) := Seven.dot_dvd V w
    obtain ⟨t,m⟩ := u
    refine ⟨t,?_⟩
    simp only [dot,Grad,Pi.smul_apply,smul_eq_mul,gap] at a e m
    linear_combination A 0^2*m-n*v 0*e-n*V 0*a 0-n*V 1*a 1-n*V 2*a 2
  have q : n^2*v 0=0 := by
    apply MeshSharp.zero_of_small_dvd d
    rw [abs_mul,abs_of_nonneg (sq_nonneg n)]
    have p := mul_pos (sq_pos_of_ne_zero nz) (show (0:ℤ) < B by positivity)
    linarith
  have y := (mul_eq_zero.mp q).resolve_left (pow_ne_zero 2 nn)
  ext i
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  simpa [gap,y] using a i

#print axioms normal
#print axioms gap_zero

end
end Patch

end ThreeCubesResearch.QC
