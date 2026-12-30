import Dec30HAPoleGrid

/-! Nonconstant integral polynomial values on any progression can have arbitrarily many distinct prime divisors outside a fixed set. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Polynomial PrescribedSplice
variable {s u v h a' : ℤ} {S : Finset ℕ}

def Factors (a h : ℤ) (S : Finset ℕ) :=
  ∀ p ∈ S,p.Prime ∧ (p:ℤ) ∣ h ∧ ¬(p:ℤ) ∣ a

theorem Factors.grow (x : Factors a' h S) (l : v ≠ h) (r : v ≠ -h)
    (d : a'*h^2 ∣ v-h) :
    ∃ T : Finset ℕ,T.card=S.card+1 ∧ Factors a' v T := by
  obtain ⟨z,d⟩ := d
  let b := 1+a'*h*z
  have e : v=h*b := by unfold b;linear_combination d
  have n : b.natAbs ≠ 1 := by
    intro k
    rcases (show b=1 ∨ b= -1 by omega) with w|w
    · exact l (by rw [e,w,mul_one])
    exact r (by rw [e,w,mul_neg_one])
  obtain ⟨p,hp,f⟩ := Nat.exists_prime_and_dvd n
  have i := Int.natCast_dvd.mpr f
  have t : ¬(p:ℤ) ∣ a'*h := by
    intro c
    have j : (p:ℤ) ∣ 1 := by simpa [b] using dvd_sub i (dvd_mul_of_dvd_left c z)
    exact hp.not_dvd_one (by exact_mod_cast j)
  have q : ¬(p:ℤ) ∣ h := fun c => t (dvd_mul_of_dvd_right c _)
  have m : p ∉ S := fun g => q (x p g).2.1
  refine ⟨insert p S,card_insert_of_notMem m,?_⟩
  rw [e]
  intro y hy
  rcases mem_insert.mp hy with rfl | g
  · exact ⟨hp,dvd_mul_of_dvd_right i _,fun c => t (dvd_mul_of_dvd_left c _)⟩
  exact ⟨(x y g).1,dvd_mul_of_dvd_left (x y g).2.1 _,(x y g).2.2⟩

theorem many_values (P : ℤ[X]) (e : P.eval 0 ≠ P.eval 1)
    (s u a : ℤ) (sn : s ≠ 0) (an : a ≠ 0) (k : ℕ) :
    ∃ v : ℤ, ∃ S : Finset ℕ, S.card=k ∧ P.eval (u+v*s) ≠ 0 ∧ Factors a (P.eval (u+v*s)) S := by
  have f : P ≠ 0 := fun c => e (by simp [c])
  induction k with
  | zero =>
    obtain ⟨v,l⟩ := avoid_on_AP P f u s sn
    exact ⟨v,∅,rfl,l,fun _ i => (notMem_empty _ i).elim⟩
  | succ k ih =>
    obtain ⟨v,S,card,pos,x⟩ := ih
    let h := P.eval (u+v*s)
    have p : h ≠ 0 := pos
    have diff (b : ℤ) : P-Polynomial.C b ≠ 0 := fun c => e (by simp [sub_eq_zero.mp c])
    obtain ⟨w,y⟩ := avoid_on_AP (P*(P-Polynomial.C h)*(P-Polynomial.C (-h)))
      (mul_ne_zero (mul_ne_zero f (diff h)) (diff _)) (u+v*s) (a*h^2*s) (by positivity)
    let t := v+w*(a*h^2)
    have z : u+v*s+w*(a*h^2*s)=u+t*s := by unfold t;ring
    rw [z] at y
    simp only [eval_mul,eval_sub,eval_C,mul_ne_zero_iff,sub_ne_zero] at y
    have g : a*h^2 ∣ (u+t*s) - (u+v*s) := ⟨w*s,by unfold t;ring⟩
    obtain ⟨T,c,b⟩ := x.grow y.1.2 y.2 (g.trans (sub_dvd_eval_sub _ _ P))
    exact ⟨t,T,c.trans (congrArg Nat.succ card),y.1.1,b⟩

#print axioms many_values

end
end ThreeCubesResearch.HA
