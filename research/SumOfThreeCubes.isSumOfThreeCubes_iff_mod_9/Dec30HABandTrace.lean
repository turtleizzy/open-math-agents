import Dec30HABandLock

/-! One short integer per row captures all successful multipliers, including those meeting M. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Band

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}
open Port
variable {R G N H s u h : ℕ} {w z' : ℤ}


theorem mask (p : 0 < b) (v : b < 2^(k+1))
    (e : ∀ g : ℕ, g ∣ b → M.Coprime g → g ∣ a) : b ∣ a*M^k := by
  induction k generalizing b with
  | zero =>
    have : b=1 := by norm_num at v;omega
    rw [this];exact one_dvd _
  | succ k ih =>
    by_cases c : M.Coprime b
    · exact dvd_mul_of_dvd_left (e b dvd_rfl c) _
    let z := M.gcd b
    have q : 0 < z := Nat.gcd_pos_of_pos_right M p
    have d : 2 ≤ z := by
      change z ≠ 1 at c
      omega
    obtain ⟨t,u⟩ := (show z ∣ b from Nat.gcd_dvd_right M b)
    have r : t∣b := ⟨z,u.trans (mul_comm ..)⟩
    have tp := Nat.pos_of_dvd_of_pos r p
    have w : t < 2^(k+1) := by
      rw [u,pow_succ' _ (k+1)] at v
      exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right _ d).trans_lt v)
    have f := ih tp w (fun g a c => e g (a.trans r) c)
    rw [u,mul_comm z,pow_succ,←mul_assoc]
    exact mul_dvd_mul f (Nat.gcd_dvd_left ..)

def Admits (n : ℤ) (T : ℕ → Vec) (R q : ℕ) :=
  ∃ X, Hit n T q X ∧ tiny R q X

theorem Stage.trace {F : Vec → ℤ} (v : Stage M N R u h w) (r : 2 ≤ N)
    (c : 0 < C) (l : 2*C ≤ (N:ℤ)) (row : Row n T)
    (a : Label n C M (N^R) (N^second R u) h T F) :
    ∃ z : ℕ, 0 < z ∧ z ≤ N^(6*R) ∧
      ∀ b : ℕ, 0 < b → b ≤ N → Admits n T R (h*b*(N^R*N^R)) →
        b ∣ z*M^(Nat.log 2 N) := by
  by_cases y : ∃ X, Core R N u h n T X
  · obtain ⟨X,y⟩ := y
    obtain ⟨d,b⟩ := v.bound r c l a y
    refine ⟨(F X).natAbs,Int.natAbs_pos.mpr d,?_,?_⟩
    · exact_mod_cast (show ((F X).natAbs:ℤ) ≤ (N:ℤ)^(6*R) by rw [Int.natCast_natAbs];exact b)
    rintro b p t ⟨Y,i,s⟩
    have e := v.lock r c l a y (v.core row r p t i s)
    rw [e]
    apply mask p (t.trans_lt (Nat.lt_pow_succ_log_self (by decide : (1:ℕ)<2) N))
    intro g a' co
    have np : 0 < N := by omega
    have hp := v.pos np
    have z : Hit n T (h*g*(N^R*N^R)) Y := Hit.down row i (by positivity)
      (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left h a') _)
    exact Int.natCast_dvd.mp (a.tag g (Nat.pos_of_dvd_of_pos a' p) co Y z).2.1
  refine ⟨1,by decide,one_le_pow₀ (by omega),?_⟩
  rintro b p t ⟨X,i,s⟩
  exact (y ⟨X,v.core row r p t i s⟩).elim

#print axioms Stage.trace


end Band

end
end ThreeCubesResearch.HA
