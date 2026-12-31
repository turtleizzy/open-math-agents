import Dec30HABandTrace

/-! An integer of polynomial size contains every multiplier admitting a hit below the improved height threshold in any of the rows. -/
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

variable {P : ℕ → ℕ → Vec} {F : ℕ → Vec → ℤ}


theorem pole_divisor (a : Center n D A M p l T) (pr : p.Prime) : p ∣ M := by
  by_contra no
  have h := (a.away p pr.pos (pr.coprime_iff_not_dvd.mpr no).symm l).dvd
  exact a.unit ((dvd_sub_left (dvd_mul_of_dvd_left a.pole (T p l))).mp h)

def Captured (n : ℤ) (P : ℕ → ℕ → Vec) (m M N R q z : ℕ) :=
  N^(2*R) ≤ q ∧ q ≤ N^(3*R) ∧ 0 < z ∧ z ≤ N^(6*R*m+M) ∧
    ∀ b : ℕ, 0 < b → b ≤ N → ∀ i < m, Admits n (P i) R (q*b) → b ∣ z

theorem Stage.capture (v : Stage M N R u h w) (r : 2 ≤ N) (mp : 0 < M)
    (c : 0 < C) (l : 2*C ≤ (N:ℤ)) (row : ∀ i < m, Row n (P i))
    (a : ∀ i < m, Label n C M (N^R) (N^second R u) h (P i) (F i)) :
    ∃ q z, Captured n P m M N R q z := by
  have np : 0 < N := by omega
  choose! z p s d using fun i (u : i < m) => v.trace r c l (row i u) (a i u)
  let A := ∏ i ∈ range m,z i
  have ap : 0 < A := prod_pos (fun i j => p i (mem_range.mp j))
  have e : A ≤ N^(6*R*m) := by
    rw [pow_mul]
    simpa using prod_le_prod' (s:=range m) (fun i j => s i (mem_range.mp j))
  have t : M^Nat.log 2 N ≤ N^M := by
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=M)).le _).trans
    rw [←pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 np.ne') _
  have j := v.first
  have i := v.room
  refine ⟨h*(N^R*N^R),A*M^Nat.log 2 N,?_,?_,Nat.mul_pos ap (Nat.pow_pos mp),?_,?_⟩
  · rw [mul_comm 2,pow_mul,sq]
    exact Nat.le_mul_of_pos_left _ (v.pos np)
  · apply (Nat.mul_le_mul_right _ v.high).trans
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right np (by omega)
  · rw [pow_add]
    exact Nat.mul_le_mul e t
  intro b bp bn i u w
  rw [mul_right_comm] at w
  exact (d i u b bp bn w).trans (Nat.mul_dvd_mul_right
    (dvd_prod_of_mem z (mem_range.mpr u)) _)

theorem capture (y : Centered n M p m P) (nc : ∀ z : ℤ, z^3 ≠ n)
    (pr : p.Prime) (mp : 0 < M) (s : 0 < m) (v : ∀ i < m, Gentle n M p (P i)) :
    ∃ L : ℕ, ∀ N : ℕ, (∃ j : ℕ, N=p^j) → L ≤ N →
      ∃ q z, Captured n P m M N (Torus.scale m) q z := by
  obtain ⟨_,_,_,a⟩ := y 0 s
  obtain ⟨C,c,t⟩ := assemble y nc pr (pole_divisor a pr) mp v
  refine ⟨2*C.natAbs+2,?_⟩
  intro N e l
  obtain ⟨u,h,w,F,b,z⟩ := t N e (by omega)
  exact b.capture (by omega) mp c (by omega) y.row z

#print axioms capture


end Band

end
end ThreeCubesResearch.HA
