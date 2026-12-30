import Dec29SwitchLoss

/-! At a growth exponent below 693 / 500 all sufficiently short gradient vectors have exactly zero discrepancy. -/
namespace ThreeCubesResearch.Switch

open Stride FX.Mesh Seven RootBarrier

variable {q E a b : ℕ} {n D : ℤ} {A X v : Vec} {T : ℕ → Vec}

def Pinned (D : ℤ) (A : Vec) (T : ℕ → Vec) :=
  ∀ Z : ℤ, 0≤ Z → ∃ N : ℕ, ∀ q : ℕ, N≤ q → ∀ v,
    Seven.parallel q v (T q) → sz v^500≤ Z*(q:ℤ)^307 → dot v (D • T q-A)=0

theorem window (p : 0< q) (small : sz v≤(q:ℤ)^2) (u : sz X≤(q:ℤ)^2) :
    |dot v (D • X-A)|≤3*(|D| +sz A)*(q:ℤ)^4 := by
  have h := sz_nonneg A
  have r : 1≤(q:ℤ)^2 := one_le_pow₀ (by omega)
  have k := sub_sz (D • X) A
  rw [sc_sz] at k
  have y : sz (D • X-A)≤(|D| +sz A)*(q:ℤ)^2 := by
    linarith [mul_le_mul_of_nonneg_left u (abs_nonneg D),mul_le_mul_of_nonneg_left r h]
  exact (dot_le _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left small
    (by decide : (0:ℤ)≤3)) y (sz_nonneg _) (by positivity)).trans_eq (by ring))

theorem pinned (f : Fixed n D A E T) (s : Slow a b T) (rate : 500*a<193*b) :
    Pinned D A T := by
  obtain ⟨C,N,h⟩ := s
  intro Z pz
  obtain ⟨L,hL⟩ := logarithmic (((18:ℤ)^500*Z)^b*C^500) (3*(|D| +sz A)) E (500*(a+b))
  refine ⟨L+N+C.natAbs+Z.natAbs+1,fun q l v u bv => ?_⟩
  have qp : 0< q := by omega
  have e := f.pos
  have sv := cheap (q:=(q:ℤ)) (by omega) (by omega) (by decide) (by decide) bv
  have st := cheap (q:=(q:ℤ)) (by omega) (by omega) (by omega) (by omega) (h q (by omega))
  obtain ⟨J,hj,w⟩ := hL q (by omega)
  by_contra ne
  have ap (i : ℕ) (_ : i≤ J) : anchored D A T (1+2*E*J+i*E) := by
    rw [show 1+2*E*J+i*E=1+E*(2*J+i) by ring]
    exact f.close _
  obtain ⟨r,pr,y,z⟩ := multiple f.row qp u (a:=1+2*E*J)
    (by omega) e (by omega) ap ne ((window qp sv st).trans_lt hj)
  have br : r≤1+3*E*J := y.trans_eq (by ring)
  have qr := h (q*r) ((by omega : N< q).trans_le (Nat.le_mul_of_pos_right _ pr))
  rw [Nat.cast_mul] at qr
  exact (w r br).not_ge (second_loss (by positivity) (sz_nonneg _) (by positivity) rate
    (first_loss (by positivity) bv z) qr)

#print axioms pinned

end ThreeCubesResearch.Switch
