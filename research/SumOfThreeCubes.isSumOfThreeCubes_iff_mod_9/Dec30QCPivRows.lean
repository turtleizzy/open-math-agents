import Dec30QCPivIff
import Dec29FXRecSector

/-! Nodal integral lifts with a small companion norm on every signed noncube. -/
namespace ThreeCubesResearch.QC

namespace Piv

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

variable {n k c r y z s : ℤ} {q : Eis} {A B : Vec ℤ} {E H : Vec Eis}


open FX.Rec

def Fresh (n c : ℤ) (q : Eis) (L : ℤ) : Prop :=
  ∃ r y z t A B E H, Packet n 1 c q r z A B E H ∧ N n A=c*(y+z) ∧
    N (n:Eis) H=gain c q*beta 0 (-c*t) ∧
    IsCoprime n t ∧ IsCoprime n (t-r) ∧
    L < |t| ∧ L < |r| ∧ |t|^4 ≤ 6*|y| ∧ L*|r|^3 < z^2

theorem Fresh.weaken {K L : ℤ} (h : Fresh n c q L) (hle : K ≤ L) : Fresh n c q K := by
  obtain ⟨r,y,z,t,A,B,E,H,h,e,u,v,w,m,o,p,s⟩ := h
  exact ⟨r,y,z,t,A,B,E,H,h,e,u,v,w,hle.trans_lt m,hle.trans_lt o,p,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (by positivity)) s⟩

theorem two (hn : ¬∃ i : ℤ, i^3=n) : 1 < |n| := by
  by_contra! b
  have d := abs_le.mp b
  have : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases this with rfl|rfl|rfl
  · exact hn ⟨-1,by decide⟩
  · exact hn ⟨0,by decide⟩
  · exact hn ⟨1,by decide⟩

theorem rows (hn : ¬∃ i : ℤ, i^3=n) {L : ℤ} (hL : 0 < L) :
    ∃ c q, Fresh n c q L := by
  let K := 4*L
  have hK : 0 < K := by unfold K; omega
  obtain ⟨a,u,Y,b,p,e,v,w⟩ := large_cubic (two hn) (factor K^2+|n|+K)
  have g := get_big hK (two hn) b p e
  have au := g.u
  have ag := g.a
  have hz : 2*|u| ≤ |Y| := by
    have : 2 ≤ K := by unfold K; omega
    nlinarith only [g.close.2,ag,au,this,abs_nonneg a,abs_nonneg u,
      mul_nonneg (abs_nonneg a) (abs_nonneg u),
      mul_le_mul_of_nonneg_right this (add_nonneg (abs_nonneg a) (abs_nonneg u))]
  have h₁ := abs_sub a (a-u)
  rw [show a-(a-u)=u by ring] at h₁
  have h₂ : L < |a-u| := by unfold K at ag; omega
  have hr : a-u ≠ 0 := abs_pos.mp (hL.trans h₂)
  have hf : form 1 (a-u) Y (-u-Y)=n := by
    rw [sub_eq_add_neg a u,nodal]
    linear_combination -e
  obtain ⟨c,q,A,B,E,H,h,t⟩ := encode hn hr hf
  refine ⟨c,q,a-u,Y,-u-Y,a,A,B,E,H,h,t,?_,v,by simpa using w,
    by unfold K at ag; omega,h₂,?_,?_⟩
  · rw [h.full hn,t,offset]
    congr 2 <;> ring
  · nlinarith only [g.defect]
  · have hb := abs_sub (-u) (-u-Y)
    rw [show -u-(-u-Y)=Y by ring,abs_neg] at hb
    have j : 4*L*|a-u|^3 < (2*|-u-Y|)^2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (show |a-u| ≤ 2*|u| from (abs_sub a u).trans (by omega)) 3) hK.le)
        (lt_of_lt_of_le g.small (pow_le_pow_left₀ (abs_nonneg _) (by omega) 2))
    rw [mul_pow,sq_abs] at j
    linarith

#print axioms Fresh.weaken
#print axioms two
#print axioms rows

end Piv

end ThreeCubesResearch.QC
