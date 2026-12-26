import Dec26LiftColumn
import Mathlib.Data.Nat.Factorization.Induction

/-! A norm prescription at every new prime of the determinant. -/
namespace ThreeCubesResearch.NormLift
open Polynomial

def form (x y : ℤ) : ℤ := x^2-x*y+y^2

theorem form_congr {m a b x y : ℤ} (ha : a ≡ x [ZMOD m]) (hb : b ≡ y [ZMOD m]) :
    form a b ≡ form x y [ZMOD m] :=
  ((ha.pow 2).sub (ha.mul hb)).add (hb.pow 2)

theorem crt {m k : ℤ} (hc : IsCoprime m k) (a b : ℤ) :
    ∃ t : ℤ, a ≡ t [ZMOD m] ∧ b ≡ t [ZMOD k] := by
  obtain ⟨u,v,he⟩ := hc
  exact ⟨u*m*b+v*k*a,Int.modEq_iff_dvd.mpr ⟨u*(b-a),by linear_combination a*he⟩,
    Int.modEq_iff_dvd.mpr ⟨v*(a-b),by linear_combination b*he⟩⟩

theorem combine {m k a b : ℤ} (hc : IsCoprime m k) (hm : a ≡ b [ZMOD m])
    (hk : a ≡ b [ZMOD k]) : a ≡ b [ZMOD m*k] :=
  Int.modEq_iff_dvd.mpr (hc.mul_dvd (Int.modEq_iff_dvd.mp hm) (Int.modEq_iff_dvd.mp hk))

theorem prime_norm {p : ℕ} (hp : p.Prime) (h6 : IsCoprime (p:ℤ) 6) (w : ℤ) :
    ∃ a b : ℤ, form a b ≡ w [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have h := fun (d : ℤ) (hd : d ∣ 6) (he : (d:ZMod p)=0) =>
    (Nat.prime_iff_prime_int.mp hp).not_isUnit (h6.isUnit_of_dvd
      (dvd_trans ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp he) hd))
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast h 3 (by decide)
  have odd : p%2=1 := by
    rcases hp.eq_two_or_odd with rfl|ho
    · exact (h 2 (by decide) ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).mpr (by decide))).elim
    · exact ho
  obtain ⟨a,b,he⟩ := FiniteField.exists_root_sum_quadratic
    (f:=(X^2-C (w:ZMod p))) (g:=C 3*X^2)
    (degree_X_pow_sub_C (by decide) _) (degree_C_mul_X_pow _ h3)
    (by rw [ZMod.card];exact odd)
  simp only [eval_sub,eval_mul,eval_pow,eval_C,eval_X] at he
  refine ⟨((a+b).val:ℤ),((2*b).val:ℤ),(ZMod.intCast_eq_intCast_iff _ _ _).mp ?_⟩
  unfold form
  push_cast
  simp only [ZMod.natCast_zmod_val]
  linear_combination he

theorem double_norm {n m : ℤ} (hc : IsCoprime m 2)
    (h : ∃ a b, n*form a b ≡ 1 [ZMOD m]) :
    ∃ a b, n*form a b ≡ 1 [ZMOD m^2] := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp h
  obtain ⟨u,v,hv⟩ := hc.pow_left (m:=2)
  let w := n*form a b
  have hl : m^2 ∣ 1-w*(v*(3-w))^2 := by
    apply ((hc.pow_left (m:=2)).pow_right (n:=2)).dvd_of_dvd_mul_left
    have h1 : 1-w=m*j := hj
    have h2 : 1-2*v=m^2*u := by linear_combination -hv
    refine ⟨j^2*(4-w)+u*(1+2*v)*w*(3-w)^2,?_⟩
    linear_combination (4-w)*(1-w+m*j)*h1+(1+2*v)*w*(3-w)^2*h2
  refine ⟨a*(v*(3-w)),b*(v*(3-w)),Int.modEq_iff_dvd.mpr ?_⟩
  convert hl using 1
  unfold w form
  ring

theorem new_norm_nat {n : ℤ} (m : ℕ) (hm : m≠0) (hc : IsCoprime (m:ℤ) (6*n)) :
    ∃ a b, n*form a b ≡ 1 [ZMOD m] := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0,0,by simp [Int.modEq_iff_dvd]⟩
  | coprime x y hx hy cp ihx ihy =>
    rw [Nat.cast_mul] at hc ⊢
    obtain ⟨a,b,h1⟩ := ihx (by omega) hc.of_mul_left_left
    obtain ⟨c,d,h2⟩ := ihy (by omega) hc.of_mul_left_right
    obtain ⟨r,hr,hr'⟩ := crt cp.isCoprime a c
    obtain ⟨s,hs,hs'⟩ := crt cp.isCoprime b d
    exact ⟨r,s,combine cp.isCoprime (((form_congr hr hs).mul_left n).symm.trans h1)
      (((form_congr hr' hs').mul_left n).symm.trans h2)⟩
  | prime_pow p k hp hk =>
    rw [Nat.cast_pow] at hc ⊢
    have hc' := hc.of_isCoprime_of_dvd_left (dvd_pow_self _ hk.ne')
    clear hm hc
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k=0
      · subst k
        rw [pow_one]
        obtain ⟨u,v,hv⟩ := hc'.of_mul_right_right
        obtain ⟨a,b,he⟩ := prime_norm hp hc'.of_mul_right_left v
        refine ⟨a,b, (he.mul_left n).trans (Int.modEq_iff_dvd.mpr ⟨u,?_⟩)⟩
        linear_combination -hv
      · have hc2 := hc'.of_mul_right_left.of_isCoprime_of_dvd_right (by decide : (2:ℤ)∣6)
        obtain ⟨a,b,he⟩ := double_norm hc2.pow_left (ih (by omega))
        refine ⟨a,b,he.of_dvd ?_⟩
        rw [←pow_mul]
        exact pow_dvd_pow _ (by omega)

#print axioms new_norm_nat

end ThreeCubesResearch.NormLift
