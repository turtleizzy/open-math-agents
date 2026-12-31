import Dec30HABandGaps

/-! Every exponent below one third is available for counting the obstructed moduli. Every sufficiently large cutoff works. -/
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


theorem scale_at (pr : p.Prime) (L : ℕ) (R : ℕ) :
    ∃ J : ℕ, ∀ H : ℕ, J ≤ H → ∃ N : ℕ, (∃ j, N=p^j) ∧ L ≤ N ∧
      N^(3*R+1) ≤ H ∧ H ≤ N^(3*R+2) := by
  let B := p^(3*R+1)
  have bp : 1 < B := one_lt_pow₀ pr.one_lt (by omega)
  refine ⟨B^(L+3*R+1),?_⟩
  intro H l
  let j := Nat.log B H
  have h : L+3*R+1 ≤ j := Nat.le_log_of_pow_le bp l
  have f := (Nat.lt_two_pow_self (n:=j)).trans_le (Nat.pow_le_pow_left pr.two_le _)
  have e : B^j=(p^j)^(3*R+1) := by unfold B;rw [←pow_mul,mul_comm, pow_mul]
  have hp : 0 < H := (Nat.pow_pos (by omega : 0 < B)).trans_le l
  refine ⟨p^j,⟨j,rfl⟩,by omega,by rw [←e];exact Nat.pow_log_le_self _ hp.ne',?_⟩
  have z : H < B^(j+1) := Nat.lt_pow_succ_log_self bp H
  rw [pow_succ,e] at z
  rw [show 3*R+2=3*R+1+1 by omega,pow_succ]
  exact z.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pr.pos (by omega)))

def span (m a : ℕ) := a*(9*Torus.scale m+8)+1
def rate (m a : ℕ) := width m (span m a)

theorem rates (m : ℕ) (v : 3*a < b) : (3*rate m a+2)*a < span m a*b := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (span m a) (show 3*a+1 ≤ b from v))
  unfold rate width reach span
  ring_nf
  omega

def Dense (n : ℤ) (P : ℕ → ℕ → Vec) (m R H A a b : ℕ) :=
  ∃ S : Finset ℕ, A*H^a < S.card^b ∧
    ∀ j ∈ S, 0 < j ∧ A ≤ j ∧ H ≤ j^2 ∧ j ≤ H ∧ Gap n P m R j

theorem dense (y : Centered n M p m P) (nc : ∀ z : ℤ, z^3 ≠ n)
    (pr : p.Prime) (mp : 0 < M) (s : 0 < m) (v : ∀ i < m, Gentle n M p (P i))
    (f : 3*a < b) (A : ℕ) :
    ∃ J : ℕ, ∀ H : ℕ, J ≤ H → Dense n P m (rate m a) H A a b := by
  let k := span m a
  let R := rate m a
  obtain ⟨L,w⟩ := gaps y nc pr mp s v k
  obtain ⟨J,l⟩ := scale_at pr (L+A+2) R
  refine ⟨J,?_⟩
  intro H e
  obtain ⟨N,t,u,low,high⟩ := l H e
  have np : 0 < N := by omega
  obtain ⟨S,h,b'⟩ := w N t (by omega)
  refine ⟨S,?_,?_⟩
  · have step := Nat.mul_le_mul_left A (Nat.pow_le_pow_left high a)
    rw [←pow_mul] at step
    have x := step.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega : A < N)
      (Nat.pow_pos np))
    rw [←pow_succ'] at x
    apply x.trans_le
    apply le_trans _ (Nat.pow_le_pow_left h b)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right np (rates m f)
  intro j d
  obtain ⟨c,g⟩ := b' j d
  obtain ⟨e,t⟩ := mem_Icc.mp c
  have rp : 2 ≤ R := by unfold R rate width reach;omega
  have u' := (Nat.le_self_pow (by omega : 2*R ≠ 0) N).trans e
  refine ⟨by omega,by omega,?_,t.trans low,g⟩
  refine high.trans (le_trans ?_ (Nat.pow_le_pow_left e 2))
  rw [←pow_mul]
  exact Nat.pow_le_pow_right np (by change 3*R+2 ≤ 2*R*2;omega)

#print axioms dense

end Band

end
end ThreeCubesResearch.HA
