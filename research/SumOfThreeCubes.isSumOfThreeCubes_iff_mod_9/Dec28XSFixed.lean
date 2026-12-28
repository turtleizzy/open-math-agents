import Dec28XSShort
import Dec27CRGreedyLift
import PairSumFibers

/-! Any fixed surplus of dyadic digits can be attained on all sufficiently
late levels. This is also true at integers forbidden modulo nine. -/
namespace ThreeCubesResearch.XS

open Polynomial

noncomputable def prefixes (u : ℤ_[2]) : Short where
  val j := u.appr j
  bound j := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast u.appr_lt j
  stable j := by
    have d := u.dvd_appr_sub_appr j (j+1) (Nat.le_succ _)
    have hd : ((2^j:ℕ):ℤ) ∣ ↑(u.appr (j+1) - u.appr j : ℕ) := by exact_mod_cast d
    rw [Nat.cast_sub (u.appr_mono (Nat.le_succ _))] at hd
    exact_mod_cast hd

theorem unit_cube {v : ℤ} (hv : (v:ZMod 2)≠0) : ∃ u : ℤ_[2], u^3=v := by
  have h1 : (v:ZMod 2)=1 := (by decide : ∀ a : ZMod 2, a≠0 → a=1) _ hv
  let f : ℤ[X] := X^3-C v
  have e : f.derivative.eval 1=3 := by simp [f]
  obtain ⟨u,h,_⟩ := PairSumFibers.hensel_simple (p:=2) f 1
    (by simp [f,h1]) (by rw [e]; decide)
  exact ⟨u,sub_eq_zero.mp (by simpa [f] using h : u^3-(v:ℤ_[2])=0)⟩

theorem prefix_precision (u : ℤ_[2]) {v : ℤ} (hv : u^3=v)
    {r j : ℕ} (hr : r≤j) :
    (2:ℤ)^(j+2*r) ∣ (prefixes (2^r*u)).val j^3 - (2:ℤ)^(3*r)*v := by
  let t := (2:ℤ_[2])^r*u
  let a := (prefixes t).val j
  have d : (2:ℤ_[2])^j ∣ t-(a:ℤ_[2]) := by
    have he := PadicInt.appr_spec j t
    rw [Ideal.mem_span_singleton] at he
    simpa [a,prefixes] using he
  obtain ⟨s,hs⟩ := d
  obtain ⟨b,hb⟩ : (2:ℤ_[2])^r ∣ (a:ℤ_[2]) := by
    rw [show (a:ℤ_[2])=t-2^j*s by linear_combination -hs]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ hr) _)
  have e : (t:ℤ_[2])^3=2^(3*r)*(v:ℤ_[2]) := by
    unfold t
    rw [mul_pow,← pow_mul,Nat.mul_comm,hv]
  have d' : (2:ℤ_[2])^(j+2*r) ∣ (a:ℤ_[2])^3-2^(3*r)*(v:ℤ_[2]) := by
    refine ⟨-s*(u^2+u*b+b^2),?_⟩
    rw [← e,pow_add,Nat.mul_comm 2 r,pow_mul, hb]
    rw [hb] at hs
    dsimp [t] at hs ⊢
    linear_combination -(2^r:ℤ_[2])^2*(u^2+u*b+b^2)*hs
  have iff := PadicInt.pow_p_dvd_int_iff (p:=2) (j+2*r) (a^3-(2:ℤ)^(3*r)*v)
  norm_num at iff
  exact iff.mp d'

theorem fixed_row (n A B v : ℤ) (r J : ℕ) (hv : (v:ZMod 2) ≠ 0)
    (hr : r ≤ J) (ha : |A| < 2^J) (hb : |B| < 2^J)
    (hn : n=A^3+B^3+(2:ℤ)^(3*r)*v) :
    ∃ z : Short, ∀ j ≥ J, Precise n (truncate A) (truncate B) z j (2*r) := by
  obtain ⟨u,hu⟩ := unit_cube hv
  refine ⟨prefixes (2^r*u),?_⟩
  intro j hj
  have hq := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) hj
  have eA : (truncate A).val j=A := if_pos (ha.trans_le hq)
  have eB : (truncate B).val j=B := if_pos (hb.trans_le hq)
  obtain ⟨s,hs⟩ := prefix_precision u hu (hr.trans hj)
  unfold Precise
  rw [eA,eB,hn]
  exact ⟨s,by linear_combination hs⟩

theorem fixed (n : ℤ) {r : ℕ} (hr : 0<r) :
    ∃ A B : ℤ, ∃ z : Short, ∀ j ≥ 3*r+1, Precise n (truncate A) (truncate B) z j (2*r) := by
  obtain ⟨B,hB,unit⟩ : ∃ b : ℤ, |b|≤1 ∧ ((n-b^3:ℤ):ZMod 2)≠0 := by
    by_cases nz : (n:ZMod 2)=0
    · exact ⟨1,by decide,by simp [nz]⟩
    · exact ⟨0,by decide,by simp [nz]⟩
  obtain ⟨A,v,eq,hv,ha⟩ := CubicReturn.Greedy.lift (p:=2) (a:=1) (k:=3*r)
    (by decide) (by decide) unit (by omega) (by decide : (0:ℤ)<1) 0
  norm_num at eq ha
  have hp := pow_pos (by decide : (0:ℤ)<2) (3*r)
  refine ⟨A,B,?_⟩
  exact fixed_row n A B v r (3*r+1) hv (by omega) (by rw [pow_succ]; omega)
    (by rw [pow_succ]; omega) (by linear_combination eq)

/-- For odd n a second scalar lift gives a larger surplus at a given start. -/
theorem fixed_odd (n : ℤ) (unit : (n:ZMod 2)≠0) {r : ℕ} (hr : 0<r) :
    ∃ A B : ℤ, ∃ z : Short, ∀ j ≥ 9*r+1, Precise n (truncate A) (truncate B) z j (10*r) := by
  obtain ⟨A,w,eq,hw,ha⟩ := CubicReturn.Greedy.lift (p:=2) (a:=1) (k:=9*r)
    (by decide) (by decide) unit (by omega) (by decide : (0:ℤ)<1) 0
  obtain ⟨b,v,e,hv,hb⟩ := CubicReturn.Greedy.lift (p:=2) (a:=1) (k:=6*r)
    (by decide) (by decide) hw (by omega) (by decide : (0:ℤ)<1) 0
  norm_num at eq e ha hb
  have hp := pow_pos (by decide : (0:ℤ)<2) (9*r)
  let B := (2:ℤ)^(3*r)*b
  have hB : |B| ≤ 2^(9*r) := by
    dsimp [B]
    rw [abs_mul,abs_of_pos (pow_pos (by decide : (0:ℤ)<2) _)]
    refine (mul_le_mul_of_nonneg_left hb (pow_nonneg (by decide : (0:ℤ)≤2) _)).trans_eq ?_
    rw [← pow_add]
    congr 1
    omega
  have nval : n=A^3+B^3+(2:ℤ)^(3*(5*r))*v := by
    dsimp [B]
    rw [eq,e,mul_pow,← pow_mul,mul_add,← mul_assoc,←pow_add]
    ring_nf
  have h0 := fixed_row n A B v (5*r) (9*r+1) hv (by omega) (by rw [pow_succ]; omega)
    (by rw [pow_succ]; omega) nval
  rw [show 2*(5*r)=10*r by omega] at h0
  exact ⟨A,B,h0⟩

#print axioms fixed
#print axioms fixed_odd
end ThreeCubesResearch.XS
