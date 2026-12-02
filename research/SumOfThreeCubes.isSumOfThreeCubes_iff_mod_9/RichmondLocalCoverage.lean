import BinaryCubicSurjectivity
import Mathlib.Tactic.ComputeDegree

namespace ThreeCubesResearch.RichmondLocalCoverage
open Polynomial

def rich {K : Type*} [CommRing K] (k s : K) : K×K×K×K :=
  let h := s^6-k*s^3+k^2
  ((s^3+k)*h,3*k*s^6-s^9-k^3,3*k*s^3*(s^3-k),3*s^2*h)

def Covers {p : ℕ} (k r : ZMod p) : Prop :=
  ∃ s x y z : ZMod p, s≠0 ∧
  let (a,b,c,d) := rich k s
  d≠0 ∧ a^2*x+b^2*y+c^2*z=0 ∧ d*(x^3+y^3+z^3)=r

private theorem in_chart {p : ℕ} [Fact p.Prime] (hp : 11≤p)
    {a b c d r : ZMod p} (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0) (hr : r≠0) :
    ∃ x y z, a^2*x+b^2*y+c^2*z=0 ∧ d*(x^3+y^3+z^3)=r := by
  have h3 : (3:ZMod p)≠0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p)) ((CharP.cast_eq_zero_iff _ p 3).1 h)
  have hess : (-3*b^4*c^2)^2-3*(a^6-b^6)*(-3*b^2*c^4) ≠0 := by
    rw [show (-3*b^4*c^2)^2-3*(a^6-b^6)*(-3*b^2*c^4)=3^2*a^6*b^2*c^4 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ ha))
      (pow_ne_zero _ hb)) (pow_ne_zero _ hc)
  obtain ⟨u,v,h⟩ := BinaryCubicValues.of_hessian (d:=a^6-c^6) hp
    (Or.inl (sub_ne_zero.mp hess)) (div_ne_zero hr hd)
  refine ⟨-b^2*u-c^2*v,a^2*u,a^2*v,by ring,?_⟩
  unfold BinaryCubicValues.form at h
  field_simp at h
  linear_combination h

private def good {p : ℕ} (k s : ZMod p) : Prop :=
  s*(s^6-k*s^3+k^2)*(s^3+k)*(3*k*s^6-s^9-k^3)*(s^3-k)≠0

private theorem large {p : ℕ} [Fact p.Prime] (hp : 23≤p) (k : ZMod p) :
    ∃ s, good k s := by
  classical
  let f : (ZMod p)[X] := X*(X^6-C k*X^3+C (k^2))*(X^3+C k)*
    (C (3*k)*X^6-X^9-C (k^3))*(X^3-C k)
  have deg : f.natDegree=22 := by unfold f; compute_degree!
  have hf : f≠0 := by intro e; simp [e] at deg
  obtain ⟨s,hs⟩ := f.exists_eval_ne_zero_of_natDegree_lt_card hf (by
    rw [Cardinal.mk_fintype,ZMod.card,deg]; exact_mod_cast hp)
  exact ⟨s,by simpa [f,good] using hs⟩

private theorem of_good {p : ℕ} [Fact p.Prime] (hp : 11≤p) {k r : ZMod p}
    (hk : k≠0) (hr : r≠0) (h : ∃ s, good k s) : Covers k r := by
  obtain ⟨s,hs⟩ := h
  unfold good at hs
  simp only [ne_eq,mul_eq_zero,not_or] at hs
  obtain ⟨⟨⟨⟨hs,hH⟩,hA⟩,hB⟩,hC⟩ := hs
  have h3 : (3:ZMod p)≠0 := fun e =>
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p)) ((CharP.cast_eq_zero_iff _ p 3).1 e)
  have hD := mul_ne_zero (mul_ne_zero h3 (pow_ne_zero 2 hs)) hH
  obtain ⟨x,y,z,h1,h2⟩ := in_chart hp (mul_ne_zero hA hH) hB
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 hk) (pow_ne_zero 3 hs)) hC) hD hr
  exact ⟨s,x,y,z,hs,hD,h1,h2⟩

private theorem zero_parameter {p : ℕ} [Fact p.Prime] (hp : p≠3) {r : ZMod p} (hr : r≠0) :
    Covers 0 r := by
  have h3 : (3:ZMod p)≠0 := by
    intro e
    have h := (CharP.cast_eq_zero_iff _ p 3).1 e
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).1 h)
  refine ⟨3/r,0,0,(r/3)^3,div_ne_zero h3 hr,?_⟩
  simp [rich,h3,hr]
  field_simp

private theorem small_good {p : ℕ} (hp : p=11 ∨ p=13 ∨ p=17 ∨ p=19) :
    ∀ k : ZMod p, ∃ s, good k s := by
  rcases hp with rfl|rfl|rfl|rfl <;> unfold good <;> decide +kernel


private def witness {p : ℕ} [NeZero p] (w : List ℕ) (k r : ZMod p) :
    ZMod p×ZMod p×ZMod p×ZMod p :=
  let z := w[k.val*p+r.val]?.getD 0
  ((z:ℕ),(z/p:ℕ),((z/p)/p:ℕ),(((z/p)/p)/p:ℕ))

private def Valid {p : ℕ} [NeZero p] (w : List ℕ) (k r : ZMod p) : Prop :=
  let (s,x,y,z) := witness w k r
  let (a,b,c,d) := rich k s
  s≠0 ∧ d≠0 ∧ a^2*x+b^2*y+c^2*z=0 ∧ d*(x^3+y^3+z^3)=r

private theorem covers_of_valid {p : ℕ} [NeZero p] {k r : ZMod p} {w : List ℕ}
    (h : Valid w k r) : Covers k r := by
  generalize he : witness w k r=P at h
  obtain ⟨s,x,y,z⟩ := P
  refine ⟨s,x,y,z,?_⟩
  unfold Valid at h
  rw [he] at h
  exact h

private def cert2 : List ℕ := [0, 9, 0, 9]

private theorem small2 : ∀ k r : ZMod 2, r≠0 → Covers k r := by
  have h : ∀ k r : ZMod 2, r≠0 → Valid cert2 k r := by
    unfold Valid witness rich cert2
    decide +kernel
  exact fun k r hr => covers_of_valid (h k r hr)

private def cert5 : List ℕ := [0, 376, 501, 126, 251, 0, 376, 501, 126, 251, 0, 451, 601, 151, 301, 0, 301, 151, 601, 451, 0, 451, 601, 151, 301]

private theorem small5 : ∀ k r : ZMod 5, r≠0 → Covers k r := by
  have h : ∀ k r : ZMod 5, r≠0 → Valid cert5 k r := by
    unfold Valid witness rich cert5
    decide +kernel
  exact fun k r hr => covers_of_valid (h k r hr)

private def cert7 : List ℕ := [0, 1032, 1031, 344, 1030, 345, 346, 0, 1033, 1031, 344, 1030, 345, 347, 0, 1198, 2164, 401, 1199, 2017, 400, 0, 2166, 2168, 402, 1200, 2021, 2019, 0, 1199, 1198, 2017, 2164, 400, 401, 0, 2168, 1200, 2019, 2166, 402, 2021, 0, 9, 8, 25, 11, 22, 23]

private theorem small7 : ∀ k r : ZMod 7, r≠0 → Covers k r := by
  have h : ∀ k r : ZMod 7, r≠0 → Valid cert7 k r := by
    unfold Valid witness rich cert7
    decide +kernel
  exact fun k r hr => covers_of_valid (h k r hr)

private theorem small_full {p : ℕ} (hp : p=2 ∨ p=5 ∨ p=7) :
    ∀ k r : ZMod p, r≠0 → Covers k r := by
  rcases hp with rfl|rfl|rfl
  · exact small2
  · exact small5
  · exact small7

theorem every_prime_except_three {p : ℕ} [Fact p.Prime] (hp : p≠3)
    (k r : ZMod p) (hr : r≠0) : Covers k r := by
  by_cases hk : k=0
  · subst k
    exact zero_parameter hp hr
  by_cases hbig : 23≤p
  · exact of_good (by omega) hk hr (large hbig k)
  have hh := Fact.out (p:=p.Prime)
  have h : p=2 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 := by
    interval_cases p <;> first | omega | exact False.elim ((by decide : ¬_) hh)
  rcases h with h|h|h|h
  · exact small_full (Or.inl h) k r hr
  · exact small_full (Or.inr (Or.inl h)) k r hr
  · exact small_full (Or.inr (Or.inr h)) k r hr
  · exact of_good (by omega) hk hr (small_good h k)

#print axioms every_prime_except_three
end ThreeCubesResearch.RichmondLocalCoverage
