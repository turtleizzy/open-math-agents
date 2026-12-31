import Dec30HABandNest
import Dec30HABandCount

/-! Every prescribed divisor in the indicated interval is retained in a base modulus governing a whole family of multipliers. -/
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

theorem forced (y : Centered n M p m P) (nc : ∀ z : ℤ, z^3 ≠ n)
    (pr : p.Prime) (s : 0 < m) (mp : 0 < M) (v : ∀ i < m, Gentle n M p (P i)) :
    ∃ L : ℕ, ∀ N : ℕ, (∃ j : ℕ, N=p^j) → L ≤ N → ∀ k a : ℕ, Insert M N k a →
      ∃ q z, a ∣ q ∧ Captured n P m M N (reach m k) q z := by
  obtain ⟨_,_,_,f0⟩ := y 0 s
  have dv := pole_divisor f0 pr
  choose! D A l f using fun i (a : i < m) => y i a
  let r i := fee (D i) (A i) (l i)
  let C := (2*(M:ℤ)+4*m+5)+∑ i ∈ range m,r i
  have rp (i) (_ : i ∈ range m) : 0 ≤ r i := (fee_pos ..).le
  have e := sum_nonneg rp
  have b (i) (u : i < m) : r i ≤ C := (single_le_sum rp (mem_range.mpr u)).trans (by unfold C;omega)
  have c : 0 < C := by unfold C;omega
  refine ⟨2*C.natAbs+2,?_⟩
  rintro N ⟨j,nj⟩ l k a' ins
  have t : C < (N:ℤ) := by omega
  have a : 2*M+1 ≤ N := by unfold C at t;omega
  have g : 4*m+4 ≤ N := by unfold C at t;omega
  let R := reach m k
  have nq : N^R = p^(j*R) := by rw [nj,pow_mul]
  choose! x y' z mark using fun i (a : i < m) => center_mark (f i a) (v i a) pr nq
  obtain ⟨u,h,w,st,hs,s'⟩ := nest m z mp a g ins
  have j' (i) (u' : i < m) : ∃ F, Label n C M (N^R) (N^(2*R-20*u)) h (P i) F := by
    obtain ⟨a,zr,l'⟩ := s' i u'
    obtain ⟨F,t⟩ := st.label (by omega) (f i u') nc ((b i u').trans_lt t) dv nj
      (mark i u') zr l'
    exact ⟨F,t.weaken (b i u')⟩
  choose! F v' using j'
  have r : 2 ≤ N := by omega
  have ml : 2*C ≤ (N:ℤ) := by omega
  have np : 0 < N := by omega
  choose! z p s d using fun i (u : i < m) => st.trace r c ml (y.row i u) (v' i u)
  let A := ∏ i ∈ range m,z i
  have ap : 0 < A := prod_pos (fun i j => p i (mem_range.mp j))
  have e : A ≤ N^(6*R*m) := by
    rw [pow_mul]
    simpa using prod_le_prod' (s:=range m) (fun i j => s i (mem_range.mp j))
  have t : M^Nat.log 2 N ≤ N^M := by
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=M)).le _).trans
    rw [←pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 np.ne') _
  have j := st.first
  change 1 ≤ u at j
  have i := st.room
  change 24*u ≤ R at i
  refine ⟨h*(N^R*N^R),A*M^Nat.log 2 N,dvd_mul_of_dvd_left hs _,?_,?_,Nat.mul_pos ap (Nat.pow_pos mp),?_,?_⟩
  · rw [mul_comm 2,pow_mul,sq]
    exact Nat.le_mul_of_pos_left _ (st.pos np)
  · apply (Nat.mul_le_mul_right _ st.high).trans
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right np (by omega)
  · rw [pow_add]
    exact Nat.mul_le_mul e t
  intro b bp bn i u w
  rw [mul_right_comm] at w
  exact (d i u b bp bn w).trans (Nat.mul_dvd_mul_right
    (dvd_prod_of_mem z (mem_range.mpr u)) _)

#print axioms forced

end Band

end
end ThreeCubesResearch.HA
