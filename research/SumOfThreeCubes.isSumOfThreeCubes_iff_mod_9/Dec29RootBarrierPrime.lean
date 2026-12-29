import Dec29RootBarrierPrice

/-! Instantiating the three ranges at powers of any prime at which the center has a denominator. -/
namespace ThreeCubesResearch.RootBarrier

open Stride Block

structure Bad (D : ℤ) (A : Vec) (E p : ℕ) : Prop where
  prime : p.Prime
  pe : p∣E
  pd : (p:ℤ)∣D
  pa : ¬(p:ℤ)∣A 0
  nc : coeff A 0≠0

variable {D : ℤ} {A : Vec} {E B p e H K M x m t a b h k : ℕ}

theorem Bad.localCoprime (w : Bad D A E p) (q : B=p^e) (v : ℤ) (n : ¬(p:ℤ)∣v) :
    IsCoprime (B:ℤ) v := by
  rw [q,Nat.cast_pow]
  apply IsCoprime.pow_left
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,w.prime.coprime_iff_not_dvd]
  rwa [Int.natCast_dvd] at n

theorem Bad.ranges (w : Bad D A E p) (q : B=p^e)
    (v : B=H*K*(M*(H*K))) (m : |coeff A 0| <(M:ℤ))
    (ph : 0< H) (le : H≤ K) (z : (2*(E:ℤ)+1)*|coeff A 0| <(H:ℤ)) :
    Scales D A E B H K (M*(H*K)) := by
  have pk := ph.trans_le le
  have pm : 0< M := by have := abs_nonneg (coeff A 0);omega
  have u : (B:ℤ)=(H:ℤ)*K*((M:ℤ)*(H*K)) := by exact_mod_cast v
  refine ⟨ph,pk,by positivity,le,v,w.nc,?_,?_,w.localCoprime q _ w.pa,?_,?_⟩
  · rw [u]
    linarith [mul_lt_mul_of_pos_left m (by positivity : 0<((H:ℤ)*K)^2)]
  · rw [u]
    push_cast
    linarith [mul_lt_mul_of_pos_right z (by positivity : 0<(K:ℤ)*(M*(H*K:ℤ)))]
  · intro X
    apply w.localCoprime q
    intro r
    have d := dvd_add r (dvd_mul_of_dvd_left w.pd (X 0))
    rw [sub_add_cancel] at d
    exact w.pa d
  · intro r
    symm
    apply w.localCoprime q
    rw [Int.natCast_dvd,Int.natAbs_natCast]
    intro h
    have c := (Nat.dvd_add_left (dvd_mul_of_dvd_left w.pe r)).mp h
    exact w.prime.not_dvd_one c

theorem Bad.scales (w : Bad D A E p) (r : Rates a b h k) (q : M=p^m) (u : x=p^t)
    (sm : |coeff A 0| <(M:ℤ)) (big : (2*(E:ℤ)+1)*|coeff A 0| <(x:ℤ)) :
    Scales D A E (M*x^(2*(h+k))) (x^h) (x^k) (M*(x^h*x^k)) := by
  have pp := w.prime.pos
  have px : 0< x := by rw [u]; positivity
  apply w.ranges (e:=m+t*(2*(h+k))) _ _ sm (by positivity) (Nat.pow_le_pow_right px r.hk)
  · exact big.trans_le (by exact_mod_cast Nat.le_self_pow r.hp.ne' x)
  · rw [q,u,pow_add,←pow_mul p t (2*(h+k))]
  · rw [pow_mul',pow_add]
    ring

#print axioms Bad.ranges
#print axioms Bad.scales

end ThreeCubesResearch.RootBarrier
