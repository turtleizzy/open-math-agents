import Dec29FXUnitaryOrbit

/-! Full denominator divisibility with no coprimality restrictions on b. -/
namespace ThreeCubesResearch.QC

namespace Sim
open NormGrid FX.Unitary Matrix

variable {R : Type*} [CommRing R]

variable {w z x b B e n : R} {h d : Vec R}

theorem all_columns (s : w+z+1=0) (p : w*z=1) (eq : x^3+e*b*B=n)
    (hh : B ∣ ev (z*x) h) (hd : b ∣ ev (w*x) d) (i j : Fin 3) :
    b*B ∣ (P w z x b B * C n (block n 1 h d)) i j := by
  have wu : b ∣ n-(w*x)^3 := by
    rw [mul_pow,omega_cube s p,one_mul,←eq]
    exact ⟨e*B,by ring⟩
  have zu : b*B ∣ n-(z*x)^3 := by
    rw [mul_pow,omega_cube (by rw [add_comm z w]; exact s)
      (by rw [_root_.mul_comm]; exact p),one_mul,←eq]
    exact ⟨e,by ring⟩
  let L := block n 1 h d
  let a := pick n L j
  have u : b ∣ a.s-w*x*a.t := (first_last s p (mod_pick wu hd 1 h j)).1
  have v : b*B ∣ ev (z*x) a := by
    have h₁ := (first_last s p (divides_adjoint wu hd)).2
    have h₂ : B ∣ ev (z*x) (pick n h j) := by
      have t : pick n h j = mul n h (pick n ⟨1,0,0⟩ j) := by
        rw [← pick_mul]
        congr 1
        apply Vec.ext <;> simp [mul]
      rw [t,eval_mul]
      exact dvd_add (dvd_mul_of_dvd_left hh _)
        (dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans zu) _)
    have he : a = mul n (adj n d) (pick n h j) := by
      unfold a L block
      rw [NormGrid.mul_comm,pick_sc,pick_mul]
      apply Vec.ext <;> simp [sc]
    rw [he,eval_mul]
    exact dvd_add (mul_dvd_mul h₁ h₂) (dvd_mul_of_dvd_left zu _)
  have ht : C n L 0 j=a.s := rfl
  have hu : C n L 1 j=a.t := rfl
  have hv : C n L 2 j=a.r := rfl
  change b*B ∣ (P w z x b B*C n L) i j
  fin_cases i <;> simp only [P,mul_apply,Fin.sum_univ_three,ht,hu,hv] <;> simp
  · convert mul_dvd_mul u (dvd_refl B) using 1
    change B*a.s + -(B*w*x*a.t)=(a.s-w*x*a.t)*B
    ring
  · convert v using 1
    have sq : z^2=w := omega_sq (by rw [add_comm z w]; exact s)
      (by rw [_root_.mul_comm]; exact p)
    unfold ev
    linear_combination -x^2*a.t*sq

#print axioms all_columns

end Sim

end ThreeCubesResearch.QC
