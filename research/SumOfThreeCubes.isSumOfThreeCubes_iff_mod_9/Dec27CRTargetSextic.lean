import Dec27CRTarget
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Prescribing values of the sextic multiplier at powers of split
primes congruent to one modulo twelve. -/
namespace ThreeCubesResearch.CRSplit.Full
open Whole

def sextic {R : Type*} [CommRing R] (b k : R) := k^6-20*b*k^3-8*b^2

variable {b k : ℤ} {p : ℕ}

theorem sextic_roots {F : Type*} [Field F] (h2 : (2:F)≠0) (h3 : (3:F)≠0)
    {n x : F} (hn : n≠0) (hx : sextic n x=0) :
    6*x^2*(x^3-10*n)≠0 ∧ x^3+8*n≠0 ∧ x^3-n≠0 := by
  unfold sextic at hx
  have u : (6:F)≠0 := by rw [show (6:F)=2*3 by ring]; exact mul_ne_zero h2 h3
  have v : x≠0 := by
    intro e
    apply mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 2 hn)
    linear_combination -hx+(x^5-20*n*x^2)*e
  have w : x^3-10*n≠0 := by
    intro e
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 3 h3)) (pow_ne_zero 2 hn)
    linear_combination (x^3-10*n)*e-hx
  refine ⟨mul_ne_zero (mul_ne_zero u (pow_ne_zero _ v)) w,?_,?_⟩
  · intro e
    apply mul_ne_zero (pow_ne_zero 3 u) (pow_ne_zero 2 hn)
    linear_combination hx-(x^3-28*n)*e
  intro e
  apply mul_ne_zero (pow_ne_zero 3 h3) (pow_ne_zero 2 hn)
  linear_combination (x^3-19*n)*e-hx

theorem sextic_seed (pp : p.Prime) (hs : p%3=1) (hf : p%4=1)
    (hr : ∃ a : ℤ, (p:ℤ)∣a^3-b) :
    ∃ k : ℤ, (p:ℤ)∣sextic b k := by
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨a,ha⟩ := hr
  obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega)
  obtain ⟨j,hj⟩ := split_sqrt_prime pp hs
  have ej := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hj
  have ea := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ha
  push_cast at ej ea
  let t := i*(j:ZMod p)
  have ht : t^2=3 := by unfold t; rw [mul_pow,pow_two i,←hi,ej];ring
  have hk : ((1+t)*a)^3=(10+6*t)*b := by
    rw [mul_pow,sub_eq_zero.mp ea]
    linear_combination (b:ZMod p)*(t+3)*ht
  let k := (1+t)*a
  refine ⟨k.val,?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  unfold sextic
  push_cast
  rw [ZMod.natCast_zmod_val,show k^6=(k^3)^2 by ring]
  unfold k
  rw [hk]
  linear_combination 36*(b:ZMod p)^2*ht

theorem sextic_regular_mod (pp : p.Prime) (hs : p%3=1) (hn : ¬(p:ℤ)∣b)
    (h : (p:ℤ)∣sextic b k) :
    IsCoprime (p:ℤ) (6*k^2*(k^3-10*b)) ∧ ¬(p:ℤ)∣k^3+8*b ∧ ¬(p:ℤ)∣k^3-b := by
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨h2,h3⟩ := prime_two_three pp (split_gt pp hs)
  have hd : sextic (b:ZMod p) (k:ZMod p)=0 := by
    simpa [sextic] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  obtain ⟨u,v,w⟩ := sextic_roots h2 h3 (cast_ne hn) hd
  refine ⟨cp_cast pp (by simpa using u),?_,?_⟩
  · exact fun d => v (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr d)
  exact fun d => w (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr d)

theorem sextic_move {M x y : ℤ} (e : x ≡ y [ZMOD M]) (b : ℤ) :
    sextic b x ≡ sextic b y [ZMOD M] :=
  ((e.pow 6).sub ((e.pow 3).mul_left (20*b))).sub_right _

theorem sextic_lift (pp : p.Prime) (hs : p%3=1) (hf : p%4=1)
    (hn : ¬(p:ℤ)∣b) (hr : ∃ a : ℤ, (p:ℤ)∣a^3-b)
    {R : ℤ} (hR : (p:ℤ)∣R) (i : ℕ) :
    ∃ k : ℤ, sextic b k ≡ R [ZMOD (p:ℤ)^i] := by
  obtain ⟨x,hx⟩ := sextic_seed pp hs hf hr
  obtain ⟨k,_,hk⟩ := lift_root (fun u => sextic b u-R) (fun u => 6*u^2*(u^3-10*b))
    (fun u v => ⟨15*u^4+20*u^3*v+15*u^2*v^2+6*u*v^3+v^4-20*b*(3*u+v),
      by unfold sextic;ring⟩) (dvd_sub hx hR)
    (fun y e => (sextic_regular_mod pp hs hn ((sextic_move e b).dvd_iff.mpr hx)).1) i
  exact ⟨k,Int.ModEq.symm (Int.modEq_iff_dvd.mpr (dvd_trans (pow_dvd_pow _ (by omega)) hk))⟩

#print axioms sextic_seed
#print axioms sextic_lift
end ThreeCubesResearch.CRSplit.Full
