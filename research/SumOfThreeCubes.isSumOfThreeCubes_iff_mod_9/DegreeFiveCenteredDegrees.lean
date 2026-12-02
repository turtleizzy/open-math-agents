import LowDegreePolynomialObstruction
import Mathlib.Data.Rat.Denumerable
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp

namespace ThreeCubesResearch.DegreeFiveCenteredDegrees
open Polynomial

def Shape (H D Z : ℚ[X]) (m n : ℚ) : Prop :=
  H.natDegree = 2 ∧ D.natDegree = 5 ∧ Z.natDegree = 4 ∧
  H.leadingCoeff*D.leadingCoeff^2=Z.leadingCoeff^3 ∧
  Z^3-H*D^2-C (1/108 : ℚ)*H^3=C m*X+C n

private theorem low {p : ℚ[X]} (h : p.natDegree ≤ 5) (e : p.coeff 5=0) : p.natDegree≤4 := by
  by_contra! hn
  have hd : p.natDegree=5 := by omega
  have ne : p≠0 := by rintro rfl; simp at hd
  exact (leadingCoeff_ne_zero.mpr ne) (by rwa [←hd,coeff_natDegree] at e)

private theorem ordered {f g z : ℚ[X]} {m n : ℚ}
    (eqn : f^3+g^3+z^3=C m*X+C n) (hm : m≠0)
    (df : f.natDegree≤5) (dg : g.natDegree≤5) (_dz : z.natDegree≤4)
    (opp : g.coeff 5 = -f.coeff 5) (high : f.coeff 5≠0) :
    ∃ H D Z : ℚ[X], Shape H D Z m n := by
  let H := C (-3:ℚ)*(f+g)
  let D := C (1/2:ℚ)*(f-g)
  have dhle : H.natDegree≤5 := by
    exact (natDegree_C_mul_le ..).trans (natDegree_add_le_of_degree_le df dg)
  have dh : H.natDegree≤4 := low dhle (by simp [H,coeff_add,opp])
  have ddle : D.natDegree≤5 := by
    exact (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans (max_le df dg))
  have dd : D.natDegree=5 := natDegree_eq_of_le_of_coeff_ne_zero ddle (by
    have : (1/2:ℚ)*(f.coeff 5 - g.coeff 5) = f.coeff 5 := by rw [opp]; ring
    simpa only [D,coeff_C_mul,coeff_sub,this] using high)
  have de : D≠0 := by rintro e; simp [e] at dd
  have dt : (C m*X+C n).natDegree=1 := by
    have pp : (C m*X).natDegree=1 := by rw [natDegree_C_mul_of_isUnit hm.isUnit,natDegree_X]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C,pp]; decide),pp]
  have hrel : z^3-H*D^2-C (1/108:ℚ)*H^3=C m*X+C n := by
    unfold H D
    rw [← eqn]
    apply Polynomial.funext
    intro t
    simp only [eval_pow,eval_mul,eval_C,eval_add,eval_sub]
    ring
  have hH : H≠0 := by
    intro e
    have ze : z^3=C m*X+C n := by simpa [e] using hrel
    have deq := congrArg natDegree ze
    rw [natDegree_pow,dt] at deq
    omega
  let G := H*D^2
  let F := C (1/108:ℚ)*H^3+(C m*X+C n)
  have ge : G.natDegree=H.natDegree+10 := by
    rw [show G=H*D^2 from rfl,natDegree_mul hH (pow_ne_zero _ de),natDegree_pow,dd]
  have fe : F.natDegree<G.natDegree := by
    have dF := natDegree_add_le (C (1/108:ℚ)*H^3) (C m*X+C n)
    rw [natDegree_C_mul_of_isUnit (by norm_num : IsUnit (1/108:ℚ)),natDegree_pow,dt] at dF
    change (C (1/108:ℚ)*H^3+(C m*X+C n)).natDegree<G.natDegree
    omega
  have eql : z^3=G+F := by dsimp only [G,F]; linear_combination hrel
  have deg := congrArg natDegree eql
  rw [natDegree_pow,natDegree_add_eq_left_of_natDegree_lt fe,ge] at deg
  have dz4 : z.natDegree=4 := by omega
  have dh2 : H.natDegree=2 := by omega
  have lead := congrArg leadingCoeff eql
  rw [leadingCoeff_pow,leadingCoeff_add_of_degree_lt' (degree_lt_degree fe)] at lead
  refine ⟨H,D,z,dh2,dd,dz4,?_,hrel⟩
  simpa only [G,leadingCoeff_mul,leadingCoeff_pow] using lead.symm

theorem of_bounded_section {x y z : ℚ[X]} {m n : ℚ} (hm : m≠0)
    (dx : x.natDegree≤5) (dy : y.natDegree≤5) (dz : z.natDegree≤5)
    (eqn : x^3+y^3+z^3=C m*X+C n) : ∃ H D Z : ℚ[X], Shape H D Z m n := by
  have cube (p : ℚ[X]) (hp : p.natDegree≤5) : (p^3).coeff 15=p.coeff 5^3 := by
    by_cases d : p.natDegree=5
    · have e : (p^3).natDegree=15 := by rw [natDegree_pow,d]
      rw [←e,coeff_natDegree,leadingCoeff_pow,←d,coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (p:=p^3) (by rw [natDegree_pow]; omega),
          coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<5)]; norm_num
  have ce := congrArg (fun p : ℚ[X] => p.coeff 15) eqn
  simp [coeff_add,cube x dx,cube y dy,cube z dz] at ce
  have nz : ¬(x.coeff 5=0 ∧ y.coeff 5=0 ∧ z.coeff 5=0) := by
    rintro ⟨a,b,c⟩
    exact LowDegreePolynomialObstruction.no_linear_section_deg_le_four x y z
      (low dx a) (low dy b) (low dz c) m n hm eqn
  have opp {a b : ℚ} (h : a^3+b^3=0) : b= -a :=
    (show Odd 3 by decide).pow_injective (by linear_combination h)
  rcases LowDegreePolynomialObstruction.rat_cube_sum_zero ce with ex|ey|ez
  · have h : z.coeff 5= -y.coeff 5 := opp (by simpa [ex] using ce)
    have ne : y.coeff 5≠0 := fun e => nz ⟨ex,e,by simp [h,e]⟩
    exact ordered (f:=y) (g:=z) (z:=x) (by linear_combination eqn) hm dy dz (low dx ex) h ne
  · have h : x.coeff 5= -z.coeff 5 := opp (by rw [ey] at ce; linear_combination ce)
    have ne : z.coeff 5≠0 := fun e => nz ⟨by simp [h,e],ey,e⟩
    exact ordered (f:=z) (g:=x) (z:=y) (by linear_combination eqn) hm dz dx (low dy ey) h ne
  · have h : y.coeff 5= -x.coeff 5 := opp (by simpa [ez] using ce)
    have ne : x.coeff 5≠0 := fun e => nz ⟨e,by simp [h,e],ez⟩
    exact ordered eqn hm dx dy (low dz ez) h ne

end ThreeCubesResearch.DegreeFiveCenteredDegrees
