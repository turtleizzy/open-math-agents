import Dec26PellRegular
import Mathlib.RingTheory.Polynomial.IsIntegral

/-! Elementary Wronskian bound for a rational parametrization of a
double cover of the line. No conditions on the poles are needed. -/
namespace ThreeCubesResearch.PellReturn
open Polynomial

variable {K : Type*} [Field K] {u v p q : K[X]} {m n : ℕ}

noncomputable def jac (u v : K[X]) := derivative u*v-u*derivative v

theorem jac_small (h : 0 < max u.natDegree v.natDegree) :
    (jac u v).natDegree < 2*max u.natDegree v.natDegree := by
  exact lt_of_le_of_lt (natDegree_sub_le _ _)
    (max_lt (lt_of_le_of_lt natDegree_mul_le (by have := natDegree_derivative_le u; omega))
      (lt_of_le_of_lt natDegree_mul_le (by have := natDegree_derivative_le v; omega)))

theorem jac_bound (hp : p.natDegree ≤ n) :
    (jac u v * binary u v n (derivative p)).natDegree ≤
      2*v.natDegree+(binary u v n p).natDegree := by
  unfold jac
  rw [←binary_derivative hp]
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
    (natDegree_mul_le.trans ?_))
  · rw [natDegree_pow]
    have := natDegree_derivative_le (binary u v n p)
    omega
  · refine Nat.add_le_add ?_ le_rfl
    apply natDegree_mul_le.trans
    have ht := natDegree_mul_le (p:=C (n:K)) (q:=v)
    rw [natDegree_C] at ht
    have := natDegree_derivative_le v
    omega

variable [CharZero K]

theorem jac_nonzero (h : 0 < max u.natDegree v.natDegree) (hc : IsCoprime u v) :
    jac u v ≠ 0 := by
  intro e
  by_cases hn : u.natDegree ≠ 0
  · have hd : u ∣ derivative u :=
      hc.dvd_of_dvd_mul_right ⟨derivative v, sub_eq_zero.mp e⟩
    exact (natDegree_derivative_lt hn).not_ge
      (natDegree_le_of_dvd hd (mt derivative_eq_zero.mp hn))
  · have hn' : v.natDegree ≠ 0 := by omega
    have hd : v ∣ derivative v :=
      hc.symm.dvd_of_dvd_mul_left ⟨derivative u,(sub_eq_zero.mp e).symm.trans (mul_comm _ _)⟩
    exact (natDegree_derivative_lt hn').not_ge
      (natDegree_le_of_dvd hd (mt derivative_eq_zero.mp hn'))

theorem cover_degree {w : K[X]} {c : K} (hp : p.natDegree=n)
    (hs : Squarefree p) (hd : 0 < max u.natDegree v.natDegree)
    (hc : IsCoprime u v) (he : binary u v n p = C c*w^2) :
    n < 4 := by
  have hn : p ≠ 0 := hs.ne_zero
  have cop := binary_mod hp hn hc
  have hs' : IsCoprime p (derivative p) := PerfectField.separable_iff_squarefree.mpr hs
  have hd' := (natDegree_derivative_le p).trans (show p.natDegree-1 ≤ n by omega)
  have hG := binary_coprime hp.le hd' hs' cop
  have hW : w ∣ binary u v n p := ⟨C c*w,by rw [he]; ring⟩
  have hD : w ∣ derivative (binary u v n p) := by
    rw [he,pow_two,derivative_mul,derivative_mul,derivative_C]
    exact ⟨2*C c*derivative w,by ring⟩
  have hj : w ∣ jac u v := by
    apply (hG.of_isCoprime_of_dvd_left hW).dvd_of_dvd_mul_right
    unfold jac
    rw [←binary_derivative hp.le]
    exact dvd_sub (dvd_mul_of_dvd_right hD _) (dvd_mul_of_dvd_right hW _)
  have hw := natDegree_le_of_dvd hj (jac_nonzero hd hc)
  have hm := jac_small hd
  have hh' : (binary u v n p).natDegree ≤ 2*w.natDegree := by
    rw [he]
    exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_pow,zero_add])
  by_contra! h
  by_cases hl : v.natDegree < u.natDegree
  · have := (binary_full hp hn hl hc).1
    have h4 := Nat.mul_le_mul_right u.natDegree h
    omega
  have h4 := Nat.mul_le_mul_right v.natDegree h
  have hu := le_of_not_gt hl
  have hdrop := binary_no_drop hp.le hd' hs' hu
  have he' : binary u v n (derivative p) ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at hdrop
    omega
  have htop := jac_bound (u:=u) (v:=v) hp.le
  rw [natDegree_mul (jac_nonzero hd hc) he'] at htop
  omega

omit [CharZero K] in
theorem square_factor (p : K[X]) (hp : p ≠ 0) :
    ∃ a b : K[X], p = a^2*b ∧ Squarefree b := by
  induction p using Polynomial.degree_lt_wf.induction with
  | h p ih =>
    by_cases hs : Squarefree p
    · exact ⟨1,p,by simp,hs⟩
    unfold Squarefree at hs
    push Not at hs
    obtain ⟨a,⟨b,hb⟩,ha⟩ := hs
    have h0 := hb ▸ hp
    have han := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h0).1).1
    have hbn := (mul_ne_zero_iff.mp h0).2
    have hap : a.natDegree ≠ 0 := by
      intro e
      have he := eq_C_of_natDegree_eq_zero e
      rw [he] at ha han
      exact ha (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using han)))
    have hlt : b.degree < p.degree := by
      apply degree_lt_degree
      rw [hb,natDegree_mul (mul_ne_zero han han) hbn,natDegree_mul han han]
      omega
    obtain ⟨x,y,eq,hsy⟩ := ih b hlt hbn
    exact ⟨a*x,y,by rw [hb,eq]; ring,hsy⟩

theorem cover_split {w : K[X]} {c : K} (hp : p.Monic)
    (hd : 0 < max u.natDegree v.natDegree) (hc : IsCoprime u v)
    (he : binary u v p.natDegree p = C c*w^2) :
    ∃ a b : K[X], a.Monic ∧ b.Monic ∧ p=a^2*b ∧ b.natDegree < 4 := by
  obtain ⟨a,b,hab,hb⟩ := square_factor p hp.ne_zero
  have hn := hp.ne_zero
  rw [hab] at hn
  obtain ⟨ha2,hb0⟩ := mul_ne_zero_iff.mp hn
  have ha : a ≠ 0 := fun e => ha2 (by simp [e])
  have ha' := binary_ne_zero ha hc hd
  have hpn := binary_ne_zero hp.ne_zero hc hd
  have hc0 : c ≠ 0 := fun e => hpn (by simp [he,e])
  let A := binary u v a.natDegree a
  let B := binary u v b.natDegree b
  have hx : A^2 * B=C c*w^2 := by
    rw [hab,natDegree_mul ha2 hb0,binary_mul le_rfl le_rfl,pow_two,
        natDegree_mul ha ha,binary_mul le_rfl le_rfl] at he
    rw [pow_two]
    exact he
  have he' : w^2 = A^2*(B*C c⁻¹) := by
    rw [←mul_assoc,hx,mul_comm _ (w^2),mul_assoc,←map_mul,mul_inv_cancel₀ hc0,map_one,mul_one]
  obtain ⟨z,hz⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show A^2 ∣ w^2 from ⟨_,he'⟩)
  have hB : B=C c*z^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha')
    rw [hx,hz,mul_pow]
    ring
  let a' := a*C a.leadingCoeff⁻¹
  let b' := b*C (a.leadingCoeff^2)
  have ham : a'.Monic := monic_mul_leadingCoeff_inv ha
  have ha0 := leadingCoeff_ne_zero.mpr ha
  have hprod : p=a'^2*b' := by
    unfold a' b'
    rw [hab,mul_pow,←map_pow,mul_mul_mul_comm,←map_mul,←mul_pow,inv_mul_cancel₀ ha0,
      one_pow,map_one,mul_one]
  refine ⟨a',b',ham,(ham.pow 2).of_mul_monic_left (hprod ▸ hp),hprod,?_⟩
  unfold b'
  rw [natDegree_mul_C (pow_ne_zero _ ha0)]
  exact cover_degree rfl hb hd hc hB

#print axioms cover_split

end ThreeCubesResearch.PellReturn
