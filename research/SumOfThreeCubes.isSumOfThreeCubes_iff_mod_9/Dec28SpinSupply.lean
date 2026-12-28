import Dec28SpinInert
import Dec28SpinLocal
import Dec28SpinPrime

/-! One signed determinant for the whole tower of congruences. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

variable {m q : ℕ} {n k x y z : ℤ}

theorem tagged (hn : n ≠ 0) (hm : 0 < m) (hc : Row n (6*m) k x y z)
    (hp : q.Prime) (hl : 6*m+n.natAbs < q) (hi : q%3=2) (hk : (q:ℤ)∣k)
    (j : ℕ) :
    ∃ a b c : ℤ, Row n (6*m*(q:ℤ)^(j+1)) k a b c := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have co : IsCoprime (q:ℤ) (6*m) := by
    apply pr.coprime_iff_not_dvd.mpr
    intro d
    have dd : q∣6*m := by exact_mod_cast d
    have := Nat.le_of_dvd (show 0 < 6*m by omega) dd
    omega
  have cn : ¬(q:ℤ)∣n := by
    intro d
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp d)
    omega
  obtain ⟨a,r⟩ := inert_start hp hi (by omega) cn hk
  have c6 := co.of_isCoprime_of_dvd_right (dvd_mul_right (6:ℤ) _)
  obtain ⟨b,w,hb⟩ := r.powers c6 hk j
  exact join_row hc hb co.symm.pow_right

theorem reserve (m q : ℕ) (hk : k ∣ 2*(q:ℤ)) (j : ℕ) :
    3*k*((m:ℤ)*q^j) ∣ 6*m*(q:ℤ)^(j+1) := by
  obtain ⟨w,hw⟩ := hk
  refine ⟨w,?_⟩
  rw [pow_succ]
  linear_combination 3*(m:ℤ)*q^j*hw

theorem prime_supply (hn : n ≠ 0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (m P : ℕ) (hm : 0 < m) :
    ∃ (q : ℕ) (k : ℤ), P+6*m+n.natAbs < q ∧ q.Prime ∧ q%3=2 ∧
      (q:ℤ) ∣ k ∧ k ∣ 2*q ∧ ∀ j : ℕ, Supplied n (3*k*((m:ℤ)*q^j)) k := by
  obtain ⟨a,b,x,y,z,h,hb⟩ := init_row ha m hm
  obtain ⟨q,k,hl,hp,hi,hd,hk,he⟩ := choose_prime hm hb (P+6*m+n.natAbs)
  refine ⟨q,k,hl,hp,hi,hd,hk,?_⟩
  intro j
  obtain ⟨u,v,w,t⟩ := tagged hn hm (h.change he) hp (by omega) hi hd j
  exact (t.reduce (reserve m q hk j)).supply

#print axioms prime_supply

end ThreeCubesResearch.Spin
