import Dec30QCFluxBase
import Dec29AGILinear

/-! The differential determinant is nonzero and inherits the order of contact, less one. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m : ℚ} {P Q : Poly} {d h j : ℕ}

theorem regular (l m : ℚ) : (D l m).eval 0 ≠ 0 := by
  have hl : 1-4*l^3≠0 := by
    intro e
    apply (AGI.Linear.no_cube_two (2*l)).1
    linear_combination -2*e
  simpa [D,discr] using hl

theorem simple (hp : P.eval 0=0) (hq : Q.eval 0≠0) : (A l m P Q).eval 0≠0 := by
  simp [A,slope,hp,hq]

theorem err_ne (hp : P.eval 0=0) (hq : Q.eval 0≠0) : E l m P Q ≠ 0 := by
  intro he
  let a := 2*(X*Q-C l*P)
  let b := P+(C m*P+2*Q)
  let c := P-(C m*P+2*Q)
  have f : a^3+b^3+c^3 = 0 := by
    dsimp [a,b,c]
    unfold E cubic at he
    linear_combination 2*he
  have bad : a*b*c=0 := by
    apply Polynomial.funext
    intro r
    rw [eval_zero,eval_mul,eval_mul]
    by_contra hn
    have ha : a.eval r≠0 := fun e => hn (by rw [e,zero_mul,zero_mul])
    have hb : b.eval r≠0 := fun e => hn (by rw [e,mul_zero,zero_mul])
    have hc : c.eval r≠0 := fun e => hn (by rw [e,mul_zero])
    have fr := congrArg (Polynomial.eval r) f
    simp only [eval_add,eval_pow,eval_zero] at fr
    exact fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree
      _ _ _ ha hb (neg_ne_zero.mpr hc) (by linear_combination fr)
  have bn : b≠0 := by
    intro e
    have h := congrArg (Polynomial.eval 0) e
    simp [b,hp,hq] at h
  have cn : c≠0 := by
    intro e
    have h := congrArg (Polynomial.eval 0) e
    simp [c,hp,hq] at h
  have az := (mul_eq_zero.mp ((mul_eq_zero.mp bad).resolve_right cn)).resolve_right bn
  have ha : X*Q-C l*P = 0 :=
    (mul_eq_zero.mp az).resolve_left (by norm_num)
  unfold E cubic at he
  rw [ha,zero_pow (by decide : 3≠0),mul_zero,zero_add] at he
  have pz := (mul_eq_zero.mp he).resolve_right (by
    intro e
    have f := congrArg (Polynomial.eval 0) e
    simp [hp,hq] at f)
  rw [pz,mul_zero,sub_zero] at ha
  exact hq (by rw [(mul_eq_zero.mp ha).resolve_left X_ne_zero,eval_zero])

theorem det_ne (hp : P.eval 0=0) (hq : Q.eval 0≠0) :
    det l m P Q ≠ 0 := by
  intro h
  have hn : (D l m*Q).eval 0 ≠ 0 := by rw [eval_mul]; exact mul_ne_zero (regular l m) hq
  have all : ∀ k : ℕ, X^(k+1) ∣ E l m P Q := by
    intro k
    induction k with
    | zero =>
      apply (show X^(0+1) = X-C (0:ℚ) by simp) ▸ dvd_iff_isRoot.mpr
      simp [IsRoot,E,cubic,hp]
    | succ k ih =>
      have hd : X^(k+1) ∣ D l m*Q*derivative (E l m P Q) := by
        rw [sub_eq_zero.mp ((wronskian l m P Q).trans (by rw [h,mul_zero]))]
        exact dvd_mul_of_dvd_right ih _
      simpa only [map_zero,sub_zero] using ICN.Thue.raise (s:=0) (k:=k) (E:=E l m P Q) hn
        (by simpa only [map_zero,sub_zero] using ih) (by simpa only [map_zero,sub_zero] using hd)
  have bad := natDegree_le_of_dvd (all (E l m P Q).natDegree) (err_ne hp hq)
  rw [natDegree_X_pow] at bad
  omega

theorem det_dvd (hp : P.eval 0=0) (hq : Q.eval 0≠0)
    (he : X^(h+1) ∣ E l m P Q) : X^h ∣ det l m P Q := by
  apply (ICN.Thue.x_coprime_of_eval (simple hp hq)).pow_left.dvd_of_dvd_mul_left
  rw [← wronskian]
  have hd : X^h ∣ derivative (E l m P Q) := by
    obtain ⟨R,hR⟩ := he
    rw [hR,derivative_mul,derivative_pow,Nat.succ_sub_one,derivative_X]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _)
  exact dvd_sub (dvd_mul_of_dvd_right hd _)
    (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow X (by omega)) he) _)

#print axioms regular
#print axioms err_ne
#print axioms det_ne
#print axioms det_dvd

end
end Flux

end ThreeCubesResearch.QC
