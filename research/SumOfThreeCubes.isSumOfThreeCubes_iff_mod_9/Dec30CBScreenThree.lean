import Dec30CBReflectDescent
import Dec30CBTuneExact

/-! Uniform cube lifting and the precision required on the orbit at three. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Reflect.Screen

open NX.Toric Turn
open scoped Classical

set_option maxHeartbeats 2500000

section Lift

variable {x y n k u : ℤ} {s : ℕ}

def AtThree (k : ℤ) (s : ℕ) : Prop := ∃ u : ℤ, ¬3∣u ∧ k=3^s*u

theorem split_three (e : k≠0) : ∃ s : ℕ, s< k.natAbs ∧ AtThree k s := by
  obtain ⟨i,u,h,l⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr e) 3 (by decide)
  have d : 3^i≤ k.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr e) ⟨u,l⟩
  have b : (k.natAbs:ℤ)=3^i*(u:ℤ) := by exact_mod_cast l
  refine ⟨i,(Nat.lt_pow_self (by decide : 1<3)).trans_le d,?_⟩
  rcases Int.natAbs_eq k with a|a
  · exact ⟨u,mt (by exact_mod_cast (fun x : (3:ℕ)∣u => x)) h,a.trans b⟩
  exact ⟨-(u:ℤ),fun j => h (by exact_mod_cast dvd_neg.mp j),a.trans (by rw [b,mul_neg])⟩

theorem cop_three (h : ¬3∣u) : IsCoprime 3 u := by
  by_cases i : u%3=1
  · exact ⟨-(u/3),1,by omega⟩
  exact ⟨u/3+1,-1,by omega⟩

theorem local_three_drop (h : Local 3 ((3^s)^3*x)) : Local 3 x := by
  intro m
  obtain ⟨t,r,e⟩ := h (s*3+m)
  rw [pow_add,pow_mul] at e
  have b : (3^s:ℤ)^3 ∣ t^3 := ⟨x-3^m*r,by linear_combination -e⟩
  obtain ⟨u,f⟩ := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp b
  refine ⟨u,r,?_⟩
  apply mul_left_cancel₀ (by positivity : (3^s:ℤ)^3≠0)
  rw [f] at e
  linear_combination e

theorem local_three_square (v : x≠0) (h : Local 3 (x^2)) : Local 3 x := by
  obtain ⟨s,-,u,i,l⟩ := split_three v
  have t : Local 3 ((3^s)^3*(u^3*x)) := by
    rw [show (3^s)^3*(u^3*x)=x^2*x^2 by rw [l];ring]
    exact h.mul h
  exact (local_three_drop t).unscale (cop_three i).symm

theorem cube_deep (u : 9∣n) (v : IsCoprime x n) (h : CubeMod n x) : Local n x := by
  obtain ⟨a,b⟩ := h
  obtain ⟨t,w⟩ := Int.modEq_iff_dvd.mp b
  have i : IsCoprime (a^3) n := by
    rw [show a^3=x+(-t)*n by linear_combination -w]
    exact v.add_mul_right_left _
  obtain ⟨l,r,e⟩ := i.of_isCoprime_of_dvd_left (dvd_pow_self a (by decide : 3≠0))
  have f : IsCoprime l n := ⟨a,r,by linear_combination e⟩
  apply Local.unscale _ f
  exact deep u ⟨l^3*t-r*(1+l*a+(l*a)^2),by
    linear_combination l^3*w+(1+l*a+(l*a)^2)*e⟩

theorem cube_lift (v : IsCoprime x n) (h : CubeMod n x) (j : Local 3 x) :
    Local (3*n) x := by
  by_cases t : 3∣n
  · apply Local.tripled _ t
    by_cases g : 9∣n
    · exact cube_deep g v h
    obtain ⟨w,rfl⟩ := t
    have q : IsCoprime 3 w := cop_three (by omega)
    obtain ⟨u,b⟩ := h
    have a : CubeMod w x := ⟨u,b.of_dvd (dvd_mul_left _ _)⟩
    exact j.crt (a.lift q v.of_mul_right_right) q
  exact j.crt (h.lift (cop_three t) v) (cop_three t)

theorem pow_step {r m : ℕ} (i : r≠0) (h : (3:ℤ)^(m*r+1)∣x^r) : (3:ℤ)^(m+1)∣x := by
  have j := (pow_dvd_pow (3:ℤ) (by omega : m*r≤ m*r+1)).trans h
  rw [pow_mul] at j
  obtain ⟨u,e⟩ := (Int.pow_dvd_pow_iff i).mp j
  obtain ⟨v,q⟩ := h
  have d : 3∣u^r := by
    refine ⟨v,?_⟩
    apply mul_left_cancel₀ (by positivity : ((3:ℤ)^m)^r≠0)
    rw [e,pow_succ,pow_mul] at q
    linear_combination q
  rw [e,pow_succ]
  exact mul_dvd_mul (dvd_refl _) (Int.prime_three.dvd_of_dvd_pow d)

#print axioms split_three
#print axioms local_three_square
#print axioms cube_lift
#print axioms pow_step

end Lift

section Precision

variable {x n k a b c : ℤ} {s : ℕ}

def Safe (s : ℕ) (x : ℤ) :=
  ¬(3:ℤ)^(s*3+1)∣x ∧ ModCube (3^(s*3+2)) x

theorem safe_of (h : Local 3 x) (u : ¬(3:ℤ)^(s*3+1)∣x) : Safe s x := ⟨u,h _⟩

theorem safe_unit (h : Local 3 x) (u : ¬3∣x) : Safe s x :=
  safe_of h (fun d => u ((dvd_pow_self _ (by omega : s*3+1≠0)).trans d))

theorem Safe.lift (v : Safe s x) : Local 3 x := by
  induction s generalizing x with
  | zero =>
    obtain ⟨i,u,h⟩ := v
    have j := (cop_three (u:=x) (by simpa using i)).symm
    exact (cube_deep (n:=9) (by decide) (show IsCoprime x 9 by
      rw [show (9:ℤ)=3^2 by decide];exact j.pow_right)
      ⟨u,Int.modEq_of_dvd h⟩).lower (by decide)
  | succ s ih =>
    obtain ⟨i,u,r,h⟩ := v
    by_cases g : 3∣x
    · have u3 : 3∣u := by
        apply Int.prime_three.dvd_of_dvd_pow (n:=3)
        have e : 3∣x-u^3 := (dvd_pow_self _ (by omega :
          (s+1)*3+2≠0)).trans ⟨r,h⟩
        exact (dvd_sub_right g).mp e
      obtain ⟨t,rfl⟩ := u3
      let y := t^3+3^(s*3+2)*r
      have f : x=3^3*y := by
        unfold y
        rw [show (s+1)*3+2=3+(s*3+2) by omega,pow_add] at h
        linear_combination h
      rw [f]
      apply Local.scale _ 3
      refine ih ⟨?_,t,r,by unfold y;ring⟩
      intro l
      apply i
      rw [f,show (s+1)*3+1=3+(s*3+1) by omega,pow_add]
      exact mul_dvd_mul (dvd_refl _) l
    have j : IsCoprime x 9 := by
      rw [show (9:ℤ)=3^2 by decide]
      exact (cop_three g).symm.pow_right
    have w : 9∣x-u^3 := by
      rw [show (9:ℤ)=3^2 by decide]
      exact (pow_dvd_pow _ (by omega : 2≤(s+1)*3+2)).trans ⟨r,h⟩
    exact (cube_deep (by decide) j ⟨u,Int.modEq_of_dvd w⟩).lower (by decide)

theorem deep_cube (v : Local 3 c) (h : (3:ℤ)^(s*3+1)∣c) : (3:ℤ)^(s*3+3)∣c := by
  obtain ⟨t,r⟩ := v (s*3+3)
  have d : (3:ℤ)^(s*3+1)∣c-t^3 := (pow_dvd_pow _ (by omega : s*3+1≤ s*3+3)).trans r
  have z := pow_step (m:=s) (r:=3) (by decide) ((dvd_sub_right h).mp d)
  apply (dvd_sub_left ?_).mp r
  rw [show s*3+3=(s+1)*3 by omega,pow_mul]
  exact pow_dvd_pow_of_dvd z 3

theorem retract (p : Entry n k a b c) (v : AtThree k s)
    (l : Local 3 b) (j : Local 3 c) (h : (3:ℤ)^(s*3+1)∣c) :
    Safe s b ∧ Safe s (c+2*a+k^3*b) := by
  have c3 : 3∣c := (dvd_pow_self _ (by omega : s*3+1≠0)).trans h
  have b3 : ¬3∣b := by
    intro d
    obtain ⟨i,u,e⟩ := p.cop
    have : 3∣(1:ℤ) := by
      rw [←e]
      exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right c3 _)
    omega
  obtain ⟨u,f,t⟩ := v
  have g : k^3=3^(s*3)*u^3 := by rw [t,mul_pow,pow_mul]
  have w := deep_cube j h
  have r : (3:ℤ)^((s*3+1)*2+1) ∣ a^2 := by
    rw [p.conic,g,show (s*3+1)*2+1=s*3+(s*3+3) by omega,pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) w
  have y := pow_step (by decide : 2≠0) r
  have e : (3:ℤ)^(s*3+2)∣c+2*a :=
    dvd_add ((pow_dvd_pow _ (by omega : s*3+2≤ s*3+3)).trans w)
      (dvd_mul_of_dvd_right y _)
  refine ⟨safe_unit l b3,?_,?_⟩
  · intro d
    have z : (3:ℤ)^(s*3+1) ∣ k^3*b :=
      (dvd_add_right ((pow_dvd_pow _ (by omega : s*3+1≤ s*3+2)).trans e)).mp d
    rw [pow_succ,g,mul_assoc] at z
    have m := (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^(s*3)≠0)).mp z
    exact (Int.prime_three.dvd_or_dvd m).elim (fun q => f (Int.prime_three.dvd_of_dvd_pow q)) b3
  obtain ⟨v,z⟩ := l.scale k (s*3+2)
  exact ⟨v,by rw [add_sub_assoc];exact dvd_add e z⟩

#print axioms Safe.lift
#print axioms retract

end Precision

end ThreeCubesResearch.Bridge.Reflect.Screen
end
