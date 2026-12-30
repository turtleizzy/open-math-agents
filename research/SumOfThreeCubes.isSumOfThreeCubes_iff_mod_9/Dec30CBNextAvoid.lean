import Dec30CBNextRoot
import Dec30CBPrivate

/-! The remaining level can avoid any finite list of rational cube classes inside a prescribed progression. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric NX.Toric.Six

set_option maxHeartbeats 2500000

namespace Extract

namespace Levels

variable {p : ℕ} {M N b : ℤ}

theorem simultaneous (hm : 0<M) (hn : 0<N) (i : IsCoprime M N) (a b h : ℤ) :
    ∃ t : ℤ, h<t ∧ a ≡ t [ZMOD M] ∧ b ≡ t [ZMOD N] := by
  obtain ⟨u,v,e⟩ := i
  let x := u*M*b+v*N*a
  let y := |x|+|h|+1
  have z : y≤y*(M*N) := le_mul_of_one_le_right (by unfold y;positivity)
    (by have : 0<M*N := by positivity
        omega)
  refine ⟨x+y*(M*N),?_,Int.modEq_of_dvd ⟨u*(b-a)+y*N,?_⟩,
    Int.modEq_of_dvd ⟨v*(a-b)+y*M,?_⟩⟩
  · unfold y at z ⊢
    linarith only [neg_le_abs x,le_abs_self h,z]
  · unfold x;linear_combination a*e
  unfold x;linear_combination b*e

theorem exactly [hp : Fact p.Prime] (i : (p:ℤ) ∣ b) (j : ¬(p:ℤ)^2 ∣ b) :
    padicValRat p (b:ℚ)=1 := by
  obtain ⟨k,z⟩ := i
  have t : ¬(p:ℤ) ∣ k := by
    rintro ⟨a,g⟩
    exact j ⟨a,by rw [z,g];ring⟩
  have kn : k≠0 := by intro e;exact t (by rw [e];simp)
  have pn : (p:ℚ)≠0 := by exact_mod_cast hp.out.ne_zero
  rw [z,Int.cast_mul,Int.cast_natCast,padicValRat.mul pn (by exact_mod_cast kn),
    padicValRat.self hp.out.one_lt,padicValRat.of_int,padicValInt.eq_zero_of_not_dvd t]
  norm_num

theorem avoid (hm : 0<M) (a h : ℤ) (bad : Finset ℚ) :
    ∃ t : ℤ, h<t ∧ a ≡ t [ZMOD M] ∧ Free bad (P t) 1 := by
  let E : ℚ → ℕ := fun x => x.num.natAbs+x.den
  obtain ⟨p,b,hp,g,j,k⟩ := new_prime (M.natAbs+bad.sup E)
  let : Fact p.Prime := ⟨hp⟩
  have co : IsCoprime M (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact (hp.coprime_iff_not_dvd.mpr (fun d => g.not_ge (by
      have := Nat.le_of_dvd (by omega) d
      omega))).symm
  have pos : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  obtain ⟨t,ht,i,q⟩ := simultaneous hm (by positivity) (co.pow_right (n:=2)) a b h
  have d : (p:ℤ) ∣ P t :=
    ((congr (q.of_dvd (dvd_pow_self _ (show 2≠0 by decide)))).dvd_iff).mp j
  have z : ¬(p:ℤ)^2 ∣ P t := fun u => k ((congr q).dvd_iff.mpr u)
  have f : ∀ x ∈ bad, x≠0 → padicValRat p x=0 := by
    intro x v hx
    have s : x.num.natAbs+x.den ≤ bad.sup E := Finset.le_sup (f:=E) v
    have n : x.num≠0 := by simpa using hx
    have m := Int.natAbs_ne_zero.mpr n
    have u := x.den_ne_zero
    have a : ¬(p:ℤ)∣x.num := by
      rw [Int.natCast_dvd]
      intro r
      have := Nat.le_of_dvd (by omega) r
      omega
    have b : ¬p∣x.den := by
      intro r
      have := Nat.le_of_dvd (by omega) r
      omega
    rw [padicValRat,padicValInt.eq_zero_of_not_dvd a,padicValNat.eq_zero_of_not_dvd b]
    norm_num
  have nn : P t≠0 := by intro e;exact z (by rw [e];simp)
  refine ⟨t,ht,i,?_⟩
  simpa using Family.free (r:=1) (z:=1) f (exactly d z) nn (by decide)

theorem divide_free {bad : Finset ℚ} {t d n : ℤ} (h : Free bad (P t) 1)
    (j : P t=d^3*n) : Free bad n 1 := by
  rintro q i ⟨x,e⟩
  apply h q i
  refine ⟨d*x,?_⟩
  rw [j,Int.cast_mul,Int.cast_pow,e]
  ring

#print axioms avoid
#print axioms divide_free
end Levels

end Extract

end ThreeCubesResearch.Bridge
