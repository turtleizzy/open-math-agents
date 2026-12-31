import Dec30HABandStage

/-! Insert any prescribed good divisor from a long interval, adjusting by one factor if the product would fall below the target range. -/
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


theorem near_top (mp : 0 < M) (v : 2*M ≤ N) :
    ∃ c : ℕ, M.Coprime c ∧ N ≤ 2*c ∧ c ≤ N := by
  let t := (N-1)/M
  refine ⟨1+M*t,by simp [Nat.coprime_add_mul_left_right],?_,?_⟩
  all_goals
    have u : (N-1)%M + M*t = N-1 := Nat.mod_add_div _ _
    have b := Nat.mod_lt (N-1) mp
    omega

def Insert (M N t a : ℕ) := M.Coprime a ∧ 2*N^t ≤ a ∧ a ≤ N^(t+1)

theorem pad (mp : 0 < M) (v : 2*M ≤ N) (p : Insert M N k a) (s : 3 ≤ u)
    (d : 24*u ≤ R) (hn : N^(R-24*u) ≤ h) (hx : h ≤ N^(R-24*u+1)) (co : M.Coprime h)
    (nz : w ≠ 0) (b : |w| ≤ (N:ℤ)^(2*u-3)) :
    ∃ c : ℕ, c ≤ N ∧ Stage M N (R+(k+1)) u (c*(a*h)) w := by
  have np : 0 < N := by omega
  have lo : N^(R+(k+1)-24*u) = N^(k+1)*N^(R-24*u) := by
    rw [←pow_add,show R+(k+1)-24*u=k+1+(R-24*u) by omega]
  have wh := b.trans (pow_le_pow_right₀ (by omega : (1:ℤ) ≤ N) (by omega : 2*u-3 ≤ 2*u-1))
  have ca := p.1.mul_right co
  by_cases l : N^(R+(k+1)-24*u) ≤ a*h
  · refine ⟨1,np,?_⟩
    rw [one_mul]
    refine ⟨by omega,by omega,l,?_,ca,nz,wh⟩
    apply (Nat.mul_le_mul p.2.2 hx).trans
    rw [←pow_add,show k+1+(R-24*u+1)=R+(k+1)-24*u+1 by omega]
  obtain ⟨c,j,g,t⟩ := near_top mp v
  refine ⟨c,t,by omega,by omega,?_,?_,j.mul_right ca,nz,wh⟩
  · rw [lo,pow_succ',←mul_assoc]
    have y : N*N^k ≤ c*a := (Nat.mul_le_mul_right (N^k) g).trans (by
      rw [mul_comm 2 c,mul_assoc]
      exact Nat.mul_le_mul_left c p.2.1)
    exact Nat.mul_le_mul y hn
  rw [pow_succ']
  exact Nat.mul_le_mul t (by omega)

theorem insert_at (v : 3*M+1 ≤ N) (mp : 0 < M) (t : ℕ) (p : a < N^t) :
    Insert M N t (1+M*(2*N^t+a)) := by
  refine ⟨by simp [Nat.coprime_add_mul_left_right],?_,?_⟩
  · have := Nat.le_mul_of_pos_left (2*N^t+a) mp
    omega
  have y := Nat.mul_le_mul_left M (show 2*N^t+a ≤ 3*N^t by omega)
  have z := Nat.mul_le_mul_right (N^t) v
  rw [pow_succ']
  nlinarith only [p,y,z,Nat.zero_le a]

#print axioms pad
#print axioms insert_at

end Band

end
end ThreeCubesResearch.HA
