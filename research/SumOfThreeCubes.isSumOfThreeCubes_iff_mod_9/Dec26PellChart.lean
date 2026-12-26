import Dec26PellIntegral

/-! From a fixed linear relation h=x+md and fixed cofactor
h^3-N=e*d to the rational sextic equation. -/
namespace ThreeCubesResearch.PellReturn
open Polynomial

variable {K : Type*} [Field K] {u v p q : K[X]} {m n : ℕ}

variable {F : Type*} [Field F] [CharZero F]

theorem row_sextic {x d w h m e N j D L B G c : F}
    (hd : d ≠ 0) (hD : D ≠ 0)
    (defD : 3*D=4*m^3-1) (defL : D*L= -2*m^2*e)
    (defB : D*(B+L^2)=4*m*e^2) (defG : 3*D*G=e^2*(12*j-4*e))
    (defc : D*c=e^2) (hx : x=h-m*d) (he : h^3-N=e*d)
    (hrow : 4*x^3+d^3+3*d*(w^2-4*j)=4*N) :
    (h^3+L*h-N)^2+B*h^2+G=c*w^2 := by
  subst x
  have hr : 3*D*d^2-12*m^2*h*d+12*m*h^2+12*j-4*e=3*w^2 := by
    apply mul_left_cancel₀ hd
    linear_combination -hrow+4*he+d^3*defD
  rw [show h^3+L*h-N=e*d+L*h by linear_combination he]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:F) ≠ 0) hD)
  linear_combination e^2*hr+6*e*d*h*defL+3*h^2*defB+defG-3*w^2*defc

variable [Algebra K[X] F] [IsFractionRing K[X] F]

theorem rational_sextic {h w : F} {N : ℤ} {L B G c : ℚ}
    (hc : c ≠ 0) (hu : h * algebraMap K[X] F v = algebraMap K[X] F u)
    (hrow : (h^3+(L:F)*h-N)^2+(B:F)*h^2+G=(c:F)*w^2) :
    ∃ W : K[X], binary u v 6 (sextic L N B (G:K)) = C (c:K)*W^2 := by
  let φ := algebraMap K[X] F
  let H := binary u v 6 (sextic L N B (G:K))
  have maprat (r : ℚ) : φ (C (r:K))=(r:F) :=
    map_ratCast (φ.comp C) r
  have mapint (a : ℤ) : φ (C (a:K))=(a:F) :=
    map_intCast (φ.comp C) a
  change h*φ v=φ u at hu
  have ha : φ H=(c:F)*(w*(φ v)^3)^2 := by
    unfold H
    rw [binary_formula]
    simp only [map_add,map_sub,map_mul,map_pow,maprat,mapint,←hu]
    linear_combination (φ v)^6*hrow
  have hi : IsIntegral K[X] ((w*(φ v)^3)^2) := by
    have eq : (w*(φ v)^3)^2=φ (C ((c⁻¹:ℚ):K)*H) := by
      rw [map_mul,maprat,ha,Rat.cast_inv,←mul_assoc,inv_mul_cancel₀
        (Rat.cast_ne_zero.mpr hc),one_mul]
    rw [eq]
    exact isIntegral_algebraMap
  obtain ⟨W,hW⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) hi
  refine ⟨W,IsFractionRing.injective K[X] F ?_⟩
  change φ H=φ (C (c:K)*W^2)
  change φ W=_ at hW
  rw [map_mul,map_pow,maprat,hW,ha]

theorem coefficients {m e D : ℚ} (hD : D ≠ 0)
    (hd : 3*D=4*m^3-1) (he : e ≠ 0) (j : ℚ) :
    ∃ L B G c : ℚ, D*L= -2*m^2*e ∧ D*(B+L^2)=4*m*e^2 ∧
      3*D*G=e^2*(12*j-4*e) ∧ D*c=e^2 ∧ c ≠ 0 ∧
      3*B*D^2 = 4*m*(m^3-1)*e^2 := by
  let L := -2*m^2*e/D
  let B := 4*m*e^2/D-L^2
  have hl : D*L= -2*m^2*e := mul_div_cancel₀ _ hD
  have hb : D*(B+L^2)=4*m*e^2 := by unfold B; rw [sub_add_cancel,mul_div_cancel₀ _ hD]
  have hk : 3*B*D^2=4*m*(m^3-1)*e^2 := by
    linear_combination 3*D*hb-3*(D*L-2*m^2*e)*hl+4*m*e^2*hd
  exact ⟨L,B,e^2*(12*j-4*e)/(3*D),e^2/D,hl,hb,
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hD),mul_div_cancel₀ _ hD,
    div_ne_zero (pow_ne_zero _ he) hD,hk⟩

end ThreeCubesResearch.PellReturn
