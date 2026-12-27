import Dec27RayPlaces
import Dec27RayHeight

/-! Construct conics with the two cutoff points and all the prescribed congruences. -/
namespace ThreeCubesResearch.RayConic
open ID

variable {n X Z : ℤ} {p l m : ℕ}

def Pass (n m s z : ℤ) : Prop :=
  ∀ i : ℕ, ∃ x : ℤ, x^3+(s-x)^3+z^3 ≡ n [ZMOD m*s^i]

theorem supply (hn : ¬∃ y : ℤ, y^3=n)
    (hm' : 6 ∣ (m:ℤ)) (hh : X^3+(1-X)^3+Z^3 ≡ n [ZMOD (m:ℤ)])
    {M : ℕ} (hM : 0 < M) (hdiv : m ∣ M)
    (hb : Bases p l) (hp : RootBase n p) (hl : RootBase n l)
    (hc : M.Coprime (p*l)) (hco : IsCoprime ((p:ℤ)*l) (2*n))
    (K : ℤ) {u v : ℝ} (hu : 1/4 ≤ u) (hv : v ≤ 1/3) (huv : u < v) :
    ∃ q z h : ℤ, K < q ∧ (∃ k : ℕ, q ∣ ((p:ℤ)*l)^k) ∧
      q^2 ≡ 1 [ZMOD (M:ℤ)] ∧ z ≡ Z [ZMOD (M:ℤ)] ∧
      u < ((z:ℝ)+q^2)/q^2 ∧ ((z:ℝ)+q^2)/q^2 < v ∧
      Band n (q^2) z q h ∧ Pass n m (q^2) z := by
  obtain ⟨q,S,hq,d1,d2,hs,hS,hd,lo,hi⟩ :=
    smooth hp hl hn hb hM hc (Z+1) (max K (64*|n|+4)) huv
  have hmu : IsCoprime (m:ℤ) ((p:ℤ)*l) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_mul,
      Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.Coprime.of_dvd_left hdiv hc
  have dv : (m:ℤ) ∣ (M:ℤ) := Nat.cast_dvd_cast hdiv
  have h3 : 3 ∣ (m:ℤ) := dvd_trans (by decide : (3:ℤ) ∣ 6) hm'
  have hd' : ∃ k : ℕ, q^2 ∣ ((p:ℤ)*l)^k := by
    obtain ⟨k,hk⟩ := d2
    exact ⟨k*2,by rw [pow_mul]; exact pow_dvd_pow_of_dvd hk _⟩
  obtain ⟨⟨h,he⟩,pas⟩ := local_row h3 hh (hS.of_dvd dv) (hs.of_dvd dv) hmu hd hco
    (d1.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) hd'
  have hw := height (lt_of_le_of_lt (le_max_right _ _) hq)
    (hu.trans_lt lo) (hi.trans_le hv) (transfer_unit hm' (hs.of_dvd dv)) he
  refine ⟨q,S-q^2,h,(le_max_left _ _).trans_lt hq,d2,hs,by simpa using hS.sub hs,
    ?_,?_,hw,pas⟩
  · simpa only [Int.cast_sub,Int.cast_pow,sub_add_cancel] using lo
  · simpa only [Int.cast_sub,Int.cast_pow,sub_add_cancel] using hi

#print axioms supply
end ThreeCubesResearch.RayConic
