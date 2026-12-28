import Dec27GEShiftWild
import Dec26GUShanksForce
import Mathlib.Data.Nat.Factorization.Induction

/-! Signed trace planes with every local lift, an explicit real point
and one remaining integer square test. -/
namespace ThreeCubesResearch.GURec.State.Shift
open GUShanks

variable {n u p Z : ℤ}

theorem all_primes (level : n=u^3+2*p^3-3*u*p*Z) (cp : IsCoprime u p)
    (pa : u ≡ n [ZMOD 2]) (m : Mark n u) (q : ℕ) [Fact q.Prime] : Near q n u := by
  by_cases a : q=2
  · subst q
    exact two level cp pa
  by_cases b : q=3
  · subst q
    exact three m
  have pr : q.Prime := Fact.out
  have hq : 5≤q := by
    have := pr.two_le
    have ne : q≠4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ pr)
    omega
  exact good_prime hq level cp

private theorem move {N : ℕ} {y z d f : ℤ}
    (h : y ≡ z [ZMOD (N:ℤ)]) (g : d ≡ f [ZMOD (N:ℤ)]) :
    (u+y+d*u)^3+y^3+(d*u)^3 ≡ (u+z+f*u)^3+z^3+(f*u)^3 [ZMOD (N:ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff] at *
  push_cast
  rw [h,g]

theorem congruence (h : ∀ (q : ℕ) [Fact q.Prime], Near q n u)
    (M : ℕ) (hM : 0<M) :
    ∃ y d : ℤ, (u+y+d*u)^3+y^3+(d*u)^3 ≡ n [ZMOD (M:ℤ)] := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0,0,by unfold Int.ModEq; simp⟩
  | prime_pow q k hq _ =>
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨d,w,e⟩ := h q
    let f : ℤ_[q] →+* ZMod (q^k) := PadicInt.toZModPow k
    refine ⟨(f w).val,d,?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using congrArg f e
  | coprime a b ha hb ab ih ij =>
    obtain ⟨y,d,e⟩ := ih (by omega)
    obtain ⟨z,f,g⟩ := ij (by omega)
    have cp : IsCoprime (a:ℤ) b := by simpa [Int.isCoprime_iff_nat_coprime] using ab
    obtain ⟨r,r₁,r₂⟩ := simultaneous cp y z
    obtain ⟨s,s₁,s₂⟩ := simultaneous cp d f
    refine ⟨r,s,?_⟩
    rw [Nat.cast_mul]
    exact combine cp ((move r₁ s₁).trans e) ((move r₂ s₂).trans g)

theorem square (hp : p≠0) (level : n=u^3+2*p^3-3*u*p*Z) :
    (∃ y z : ℤ, y+z=p ∧ (u+p)^3+y^3+z^3=n) ↔ IsSquare (p^2-4*u*(u+p+Z)) := by
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨y,z,rfl,e⟩
    refine ⟨y-z,?_⟩
    apply mul_left_cancel₀ (mul_ne_zero (show (3:ℤ)≠0 by decide) hp)
    linear_combination -4*level-4*e
  · rintro ⟨w,e⟩
    have ev : 2∣p+w := Int.prime_two.dvd_of_dvd_pow (n:=2)
      ⟨p^2+p*w-2*u*(u+p+Z),by linear_combination -e⟩
    obtain ⟨y,hy⟩ := ev
    have sq : p^2-4*u*(u+p+Z)=(2*y-p)^2 := by rw [←hy];convert e using 1;ring
    refine ⟨y,p-y,by ring,?_⟩
    apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
    linear_combination -4*level-3*p*sq

private theorem reals (level : n=u^3+2*p^3-3*u*p*Z) (pos : 0<p^2-4*u*(u+p+Z)) :
    ∃ y z : ℝ, y+z=(p:ℝ) ∧ ((u:ℝ)+p)^3+y^3+z^3=(n:ℝ) := by
  let D : ℝ := (p:ℝ)^2-4*u*((u:ℝ)+p+Z)
  have d : 0<D := by unfold D; exact_mod_cast pos
  have h : (n:ℝ)=(u:ℝ)^3+2*(p:ℝ)^3-3*u*p*Z := by exact_mod_cast level
  have w := Real.sq_sqrt d.le
  refine ⟨((p:ℝ)+Real.sqrt D)/2,(p-Real.sqrt D)/2,by ring,?_⟩
  unfold D at *
  linear_combination -h+(3*(p:ℝ)/4)*w

theorem supply (hn : 1< |n|) (h4 : n%9≠4) (h5 : n%9≠5) (H : ℤ) :
    ∃ u p Z : ℤ, H< |p| ∧ H*p^2< |u| ∧ u*p<0 ∧ n=u^3+2*p^3-3*u*p*Z ∧
      0<p^2-4*u*(u+p+Z) ∧ IsCoprime u p ∧
      (∀ (q : ℕ) [Fact q.Prime], Near q n u) ∧
      (∀ M : ℕ, 0<M → ∃ y d : ℤ, (u+y+d*u)^3+y^3+(d*u)^3 ≡ n [ZMOD (M:ℤ)]) ∧
      (∃ y z : ℝ, y+z=(p:ℝ) ∧ ((u:ℝ)+p)^3+y^3+z^3=(n:ℝ)) ∧
      ((∃ y z : ℤ, y+z=p ∧ (u+p)^3+y^3+z^3=n) ↔ IsSquare (p^2-4*u*(u+p+Z))) := by
  obtain ⟨u,p,Z,lo,hi,sg,level,pos,cp,pa,m⟩ := rows hn h4 h5 H
  have h : ∀ (q : ℕ) [Fact q.Prime], Near q n u := all_primes level cp pa m
  have hp : p≠0 := right_ne_zero_of_mul sg.ne
  exact ⟨u,p,Z,lo,hi,sg,level,pos,cp,h,congruence h,reals level pos,square hp level⟩

#print axioms supply
#print axioms square
end ThreeCubesResearch.GURec.State.Shift
