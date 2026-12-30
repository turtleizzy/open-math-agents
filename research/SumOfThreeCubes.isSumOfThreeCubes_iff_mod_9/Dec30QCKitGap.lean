import Dec30QCKitMenu

/-! The separation lower bound forces jumps of the critical order on every supported axis. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {n C : ℤ} {q r p : ℕ} {S : Set ℕ} {T : ℕ → Vec}

theorem jump (h : Row n Set.univ T) (b : Bounds C q (T q))
    (d : q ∣ r) (hr : 0 < r) (e : T q ≠ T r) :
    (q:ℤ)^4 ≤ C * sz (T r-T q)^3 := by
  have hq := Nat.pos_of_dvd_of_pos d hr
  have dv (i) : (q:ℤ) ∣ T r i - T q i := (h.2 q r ⟨hr,fun _ _ => trivial⟩ d i).dvd
  choose v hv using dv
  have f : T r-T q=(q:ℤ) • v := funext hv
  have g : T r=T q+(q:ℤ) • v := by rw [←f,add_sub_cancel]
  have nz : v ≠ 0 := by intro z;rw [z,smul_zero,add_zero] at g;exact e g.symm
  have z : (q:ℤ)^2 ∣ cube (T r)-n := dvd_trans
    (pow_dvd_pow_of_dvd (by exact_mod_cast d : (q:ℤ) ∣ (r:ℤ)) 2)
    (h.1 r ⟨hr,fun _ _ => trivial⟩)
  rw [g] at z
  have t := b.2 v nz ((hit_move hq (h.1 q ⟨hq,fun _ _ => trivial⟩) v).mp z)
  rw [f,sc_sz,abs_of_nonneg (by positivity : (0:ℤ) ≤ q)]
  linear_combination (q:ℤ)^3*t

theorem flat (x : Vec) : ∃ v : Vec, v ≠ 0 ∧ polar v x=0 := by
  by_cases a : x 0=0
  · exact ⟨![1,0,0],fun h => by have := congrFun h 0;simp at this,by simp [polar,a]⟩
  refine ⟨![x 1^2,-(x 0)^2,0],?_,by simp [polar];ring⟩
  intro h
  have e := congrFun h 1
  simp [a] at e

theorem change_late (hp : p.Prime) (m : p ∈ S) (b : Sharp C S T) (L : ℕ) :
    ∃ j, L ≤ j ∧ T (p^j) ≠ T (p^(j+1)) := by
  by_contra! f
  have stable (j : ℕ) (e : L ≤ j) : T (p^j)=T (p^L) := by
    induction j,e using Nat.le_induction with
    | base => rfl
    | succ i l ih => exact (f i l).symm.trans ih
  obtain ⟨v,nv,hv⟩ := flat (T (p^L))
  let j := L+(C*sz v^3).natAbs
  have h := (b _ (over_prime hp m j)).2 v nv
  rw [stable j (by unfold j;omega),hv,mul_zero] at h
  have t := h (dvd_zero _)
  have u : j < p^j := Nat.lt_pow_self hp.one_lt
  unfold j at *
  omega

theorem often (h : Row n Set.univ T) (hp : p.Prime) (m : p ∈ S)
    (b : Sharp C S T) (hc : 0 < C) (L : ℕ) :
    ∃ j, L ≤ j ∧ ((p^j:ℕ):ℤ)^4 ≤ 8*C*(p:ℤ)^4 * sz (T (p^j))^3 := by
  obtain ⟨j,hj,ne⟩ := change_late hp m b L
  have z := jump h (b _ (over_prime hp m j)) (pow_dvd_pow _ (by omega : j ≤ j+1))
    (pow_pos hp.pos _) ne
  have s := sub_sz (T (p^(j+1))) (T (p^j))
  have t := sz_nonneg (T (p^(j+1))-T (p^j))
  have e : 1 ≤ (p:ℤ)^4 := one_le_pow₀ (by have := hp.pos;omega)
  rcases le_total (sz (T (p^(j+1)))) (sz (T (p^j))) with u|u
  · refine ⟨j,hj,?_⟩
    have a := pow_le_pow_left₀ t (le_trans s (by linarith : _ ≤ 2*sz (T (p^j)))) 3
    have f := sz_nonneg (T (p^j))
    have y := mul_le_mul_of_nonneg_left e (show 0 ≤ 8*C*sz (T (p^j))^3 by positivity)
    linarith [mul_le_mul_of_nonneg_left a hc.le]
  refine ⟨j+1,by omega,?_⟩
  have a := pow_le_pow_left₀ t (le_trans s (by linarith : _ ≤ 2*sz (T (p^(j+1))))) 3
  have y := mul_le_mul_of_nonneg_right (z.trans (mul_le_mul_of_nonneg_left a hc.le))
    (show 0 ≤ (p:ℤ)^4 by positivity)
  rw [pow_succ p j] at y ⊢
  rw [Nat.cast_mul]
  linarith

#print axioms jump
#print axioms often

end Kit

end ThreeCubesResearch.QC
