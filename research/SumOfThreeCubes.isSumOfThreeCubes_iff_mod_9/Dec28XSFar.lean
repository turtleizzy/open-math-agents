import Dec28XSBranch

/-! A large centered residue keeps the chosen pair strictly centered forever. -/
namespace ThreeCubesResearch.XS
namespace Branch

variable {u : ℤ} {j J : ℕ}

theorem Root.far (d : Root u) (hj : J+1 ≤ j) :
    |d.val J| ≤ |d.val j| ∧
    2*|d.val j|+2*|d.val J| ≤ 2^j := by
  have e := (Exchange.congruent d.toShort (show J ≤ j by omega)).symm
  refine ⟨centered_min (d.small _) e,?_⟩
  have dd : (2:ℤ)^J ∣ 2^(j-1) := pow_dvd_pow _ (by omega)
  have pos := d.small j
  rw [show (2:ℤ)^j = 2^(j-1)*2 by rw [←pow_succ, Nat.sub_add_cancel (by omega)]] at pos ⊢
  by_cases h : 0 ≤ d.val j
  · have c : d.val J ≡ d.val j-2^(j-1) [ZMOD (2:ℤ)^J] := by
      simpa using e.sub (show (0:ℤ) ≡ 2^(j-1) [ZMOD (2:ℤ)^J]
        from Int.modEq_iff_dvd.mpr (by simpa using dd))
    have h' := centered_min (d.small _) c
    rw [abs_of_nonneg h] at pos ⊢
    rw [abs_of_nonpos (by omega : d.val j-2^(j-1) ≤ 0)] at h'
    omega
  · have c : d.val J ≡ d.val j+2^(j-1) [ZMOD (2:ℤ)^J] := by
      simpa using e.add (show (0:ℤ) ≡ 2^(j-1) [ZMOD (2:ℤ)^J]
        from Int.modEq_iff_dvd.mpr (by simpa using dd))
    have h' := centered_min (d.small _) c
    rw [abs_of_neg (lt_of_not_ge h)] at pos ⊢
    rw [abs_of_nonneg (by omega : 0 ≤ d.val j+2^(j-1))] at h'
    omega

structure Row (n : ℤ) (x y z : Short) (j r : ℕ) : Prop where
  precision : Precise n x y z j r
  size : 2*|x.val j| < 2^j ∧ 2*|y.val j| < 2^j ∧ 2*|z.val j| < 2^j
  odd : x.val j%2=1 ∧ y.val j%2=1 ∧ z.val j%2=1
  distinct : |x.val j| ≠ |y.val j| ∧ |y.val j| ≠ |z.val j| ∧ |z.val j| ≠ |x.val j|
  opposite : n*(x.val j^3+y.val j^3+z.val j^3)<0

def Opposite (n : ℤ) (J r : ℕ) : Prop :=
  ∃ x y z : Short, ∀ j ≥ J, Row n x y z j r

def negate (x : Short) : Short where
  val j := -x.val j
  bound j := by simpa using x.bound j
  stable j := by simpa [sub_eq_add_neg,add_comm] using dvd_neg.mpr (x.stable j)

theorem Opposite.neg {n : ℤ} {r : ℕ} (h : Opposite n J r) : Opposite (-n) J r := by
  obtain ⟨x,y,z,t⟩ := h
  refine ⟨negate x,negate y,negate z,?_⟩
  intro i hi
  obtain ⟨pr,sz,od,di,op⟩ := t i hi
  obtain ⟨k,hk⟩ := pr
  refine ⟨⟨-k,by simp only [negate]; linear_combination -hk⟩,?_,?_,?_,?_⟩
  · simpa [negate] using sz
  · simp only [negate]
    omega
  · simpa [negate] using di
  · simp only [negate]
    convert op using 1
    ring

theorem bounded_pair {b t z B : ℤ} (hb : 0<b) (hz : 0 ≤ z)
    (hl : b+z < |t|) (hu : 2*|t|+2*b<B) :
    (2*|b+t| < B ∧ 2*|b+ -1*t| < B ∧ 2*|z| < B) ∧
    (|b+t| ≠ |b+ -1*t| ∧ |b+ -1*t| ≠ |z| ∧ |z| ≠ |b+t|) := by
  rw [abs_of_nonneg hz]
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht] at hl hu
    rw [abs_of_nonneg (by omega : 0 ≤ b+t),abs_of_neg (by omega : b+ -1*t<0)]
    omega
  · rw [abs_of_neg (lt_of_not_ge ht)] at hl hu
    rw [abs_of_neg (by omega : b+t<0),abs_of_nonneg (by omega : 0 ≤ b+ -1*t)]
    omega

theorem tower {b z n : ℤ} {r : ℕ}
    (d : Root u) (hn : n<0) (hb : 0<b) (be : 2 ∣ b) (hz : 0 ≤ z) (zo : z%2=1)
    (hJ : 2 ≤ J) (hs : 2*b=(2:ℤ)^r)
    (eq : n = 2*b^3+2^r*u+z^3) (far : b+z < |d.val J|) :
    Opposite n (J+1) (r+1) := by
  refine ⟨combine b 1 d.toShort, combine b (-1) d.toShort, truncate z,?_⟩
  intro i hi
  obtain ⟨l,w⟩ := d.far hi
  obtain ⟨sz,di⟩ := bounded_pair hb hz (far.trans_le l)
    (show 2*|d.val i|+2*b < 2^i by omega)
  have e1 : (combine b 1 d.toShort).val i = b+d.val i := by
    simp only [combine,one_mul,cut]
    exact if_pos (by omega)
  have e2 : (combine b (-1) d.toShort).val i = b+ -1*d.val i := if_pos (by omega)
  have e3 : (truncate z).val i=z := if_pos (by omega)
  have ht := d.branch i (by omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Precise
    rw [e1,e2,e3,show i+(r+1)=r+(i+1) by omega,pow_add]
    obtain ⟨v,hv⟩ := d.solves i (by omega)
    exact ⟨v,by linear_combination (2^r:ℤ)*hv+3*(d.val i)^2*hs-eq⟩
  · rw [e1,e2,e3]; exact sz
  · rw [e1,e2,e3]; omega
  · rw [e1,e2,e3]; exact di
  · rw [e1,e2,e3]
    apply mul_neg_of_neg_of_pos hn
    rw [show (b+d.val i)^3+(b+ -1*d.val i)^3+z^3=2*b^3+6*b*d.val i^2+z^3 by ring]
    positivity

#print axioms tower
end Branch
end ThreeCubesResearch.XS
