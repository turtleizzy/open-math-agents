import Dec30QCTunnelRelation

/-! A nonzero vector cannot be short at both a large site and a sufficiently large power multiple. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

variable {g : ℕ → Pt → ℤ} {r : ℕ}

theorem scale_step (pr : Primes p q) (h : r=p ∨ r=q) :
    0 < r ∧ r ≤ p*q := by
  rcases h with rfl | rfl
  · exact ⟨pr.left.pos,Nat.le_mul_of_pos_right _ pr.right.pos⟩
  · exact ⟨pr.right.pos,Nat.le_mul_of_pos_left _ pr.left.pos⟩

theorem more (mx : Smooth p q X) (h : r=p ∨ r=q) : Smooth p q (X*r^j) := by
  obtain ⟨a,b,rfl⟩ := mx
  rcases h with rfl | rfl
  · exact ⟨a+j,b,by rw [pow_add]; ring⟩
  · exact ⟨a,b+j,by rw [pow_add]; ring⟩

theorem Table.walk (tr : Table p q A F K L R N g) (f : Row n F)
    (pr : Primes p q) (pk : 0 < K) (pl : 0 < L) (h : r=p ∨ r=q)
    (mx : Smooth p q X) (nx : N ≤ X) (lv : len v ≤ L*X) (a : cell A F (X*r^j) v) :
    g X v = g (X*r^j) v := by
  have pr0 := (scale_step pr h).1
  have px := smooth_pos pr mx
  induction j with
  | zero => simp
  | succ j ih =>
    have m := more (j:=j) mx h
    have m' := more (j:=j+1) mx h
    have pos := smooth_pos pr m
    have pos' := smooth_pos pr m'
    have e : X*r^(j+1)=X*r^j*r := by rw [pow_succ,mul_assoc]
    have dd : X*r^j ∣ X*r^(j+1) := by rw [e]; exact dvd_mul_right _ _
    have d := a.drop f pos pos' dd
    have le : X ≤ X*r^j := Nat.le_mul_of_pos_right _ (pow_pos pr0 _)
    have le' : X ≤ X*r^(j+1) := Nat.le_mul_of_pos_right _ (pow_pos pr0 _)
    have sp : Span p q (X*r^j) (X*r^(j+1)) := by
      refine ⟨m,pos,dd,?_⟩
      rw [e,mul_comm (p*q)]
      exact Nat.mul_le_mul_left _ (scale_step pr h).2
    exact (ih d).trans (tr.tie pr pk pl (selfspan pr m) sp m m'
      (nx.trans le) (nx.trans le')
      ⟨d,lv.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le) pl.le)⟩
      ⟨a,lv.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le') pl.le)⟩)

theorem Table.crash (tr : Table p q A F K L R N g) (f : Row n F)
    (pr : Primes p q) (pk : 0 < K) (pl : 0 < L) (h : r=p ∨ r=q)
    (mx : Smooth p q X) (nx : N ≤ X) (lr : R^2 < (X:ℤ)) (l : X ≤ r^j)
    (lv : len v ≤ L*X) (av : active v) (a : cell A F (X*r^j) v) : False := by
  have py := (scale_step pr h).1
  have le : X ≤ X*r^j := Nat.le_mul_of_pos_right _ (pow_pos py _)
  have my := more (j:=j) mx h
  have px := smooth_pos pr mx
  have h0 := tr.lo _ my (nx.trans le) v
    ⟨a,lv.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le) pl.le)⟩ av
  rw [← tr.walk f pr pk pl h mx nx lv a,Nat.cast_mul] at h0
  have s := tr.hi _ mx nx v ⟨a.drop f px (smooth_pos pr my) (dvd_mul_right _ _),lv⟩
  have b := h0.trans (mul_le_mul_of_nonneg_left s tr.pos.le)
  have z : ((X:ℤ)*X)^3 ≤ ((X:ℤ)*(r^j:ℕ))^3 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by exact_mod_cast l) (by positivity)) _
  have bound := z.trans b
  have e := mul_lt_mul_of_pos_right lr (by positivity : 0 < (X:ℤ)^5)
  linarith

#print axioms Table.crash

end
end Tunnel

end ThreeCubesResearch.QC
