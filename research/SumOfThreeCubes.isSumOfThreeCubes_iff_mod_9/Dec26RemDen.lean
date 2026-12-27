import Dec26RemSharp
import Dec26RemDigit

/-! The denominator of the leading correction is always divisible by three. -/
namespace ThreeCubesResearch.CuspRem
open Polynomial

private theorem reduce_top (D : ℚ[X]) (hd : D.natDegree≤3) (M : ℚ) :
    (D-C (D.coeff 3)*(X^3-C M)).natDegree≤2 := by
  have h : D-C (D.coeff 3)*(X^3-C M)=
      C (D.coeff 0)+C (D.coeff 1)*X+C (D.coeff 2)*X^2+C (D.coeff 3)*C M := by
    have ht := D.as_sum_range_C_mul_X_pow' (by omega : D.natDegree<4)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one] at ht
    linear_combination ht
  rw [h]
  compute_degree!

theorem third_digit {n x y z m : ℤ} (h : 3∣n) (hh : ¬9∣n)
    (e : n=x^3+y^3+z^3) (hm : 4*n=3*m) : 3∣z-m := by
  rcases (by omega : n%9=3 ∨ n%9=6) with h'|h'
  · have u := residues (x:=x) (y:=y) (z:=z) (by rw [←e]; exact h')
    omega
  have u : (-x)^3+(-y)^3+(-z)^3= -n := by rw [e]; ring
  have v := residues (x:=-x) (y:=-y) (z:=-z)
    (by rw [u]; change (-n)%9=3%9; omega)
  omega

theorem denominator {n x y z : ℤ} {D Z : ℚ[X]} (h : 3∣n) (hh : ¬9∣n)
    (e : n=x^3+y^3+z^3)
    (hi : Interpolates (4*(n:ℚ)) ((x+y:ℤ):ℚ) ((x-y:ℤ):ℚ) z D Z) :
    3∣(D.coeff 3).den := by
  obtain ⟨hs,_,hz⟩ := digits h hh e
  obtain ⟨hD,hZ,hp,ed,ez⟩ := hi
  have hM : 3∣4*n := by omega
  have hM' : ¬9∣4*n := by omega
  have hc := no_cuberoot hM hM'
  push_cast at hc
  have hn : Z≠0 := by
    intro h0
    rw [h0,eval_zero] at ez
    exact hz (by rw [show z=0 by exact_mod_cast ez.symm]; exact dvd_zero _)
  let u := D.coeff 3
  let E := D-C u*(X^3-C (4*(n:ℚ)))
  have hE : E.natDegree≤2 := reduce_top D hD _
  have hq : X^3-C (4*(n:ℚ)) ∣ 3*X*E^2+4*Z^3 := by
    obtain ⟨q,hq⟩ := hp
    refine ⟨q-3*X*C u*(E+D),?_⟩
    unfold E
    linear_combination hq
  obtain ⟨a,b,c,hb,ha⟩ := recover hc hn hZ hE hq
  obtain ⟨m,hm⟩ := hM
  have hm' : (4:ℚ)*n=3*m := by exact_mod_cast hm
  rw [hb,Zeval,hm'] at ez
  by_contra bad
  have hu : ¬3∣(u.den:ℤ) := by unfold u; omega
  apply no_good_den (d:=(u.den:ℤ)*(x-y)-u.num*((x+y)^3-4*n))
    hs (show ¬3∣m by omega) hu (third_digit h hh e hm) ez
  have he := congrArg (fun t : ℚ[X] => t.eval ((x+y:ℤ):ℚ)) ha
  rw [Deval] at he
  unfold E at he
  rw [eval_sub,ed,eval_mul,eval_C,eval_sub,eval_pow,eval_X,eval_C] at he
  rw [←hm']
  push_cast at he ⊢
  linear_combination -(u.den:ℚ)*he-(((x:ℚ)+y)^3-4*n)*Rat.den_mul_eq_num u

#print axioms denominator

end ThreeCubesResearch.CuspRem
