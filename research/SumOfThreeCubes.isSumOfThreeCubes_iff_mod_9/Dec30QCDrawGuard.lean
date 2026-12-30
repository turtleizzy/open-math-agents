import Dec30QCDrawNormal
import Dec30QCDrawTangent
import Dec30QCDrawRound

/-! Common quantitative estimates for a representative, its tangent lattice and its modular normal line. -/
namespace ThreeCubesResearch.QC

open Stride FX.Mesh

namespace Draw

variable {c m a b : ℤ} {β C : ℝ} {q : ℕ} {x : Vec}

structure Guard (C β : ℝ) (q : ℕ) (x : Vec) : Prop where
  bound : (sz x:ℝ) * (q:ℝ)^β ≤ C*(q:ℝ)^2
  spread : ∀ v : Vec, v ≠ 0 → (q:ℤ) ∣ 3*polar v x →
    ((q:ℝ)^β)^2 ≤ C * q * (sz v:ℝ)
  normal : ∀ v : Vec, v ≠ 0 → Normal q x v → (q:ℝ)^β ≤ C * (sz v:ℝ)
  span : ∃ r : ℤ, frame (fun w => (q:ℤ) ∣ polar w x) r ∧ (r:ℝ)*(q:ℝ)^β ≤ C*q

theorem axes (hq : 0 < q) (x : Vec) :
    frame (fun w => (q:ℤ) ∣ polar w x) q := by
  have p : 0 < (q:ℤ) := by positivity
  refine ⟨![(q:ℤ),0,0],![0,(q:ℤ),0],![0,0,(q:ℤ)],?_⟩
  simp [polar,sz,det,dot,cross,abs_of_pos p,p.le,hq.ne']

theorem sz_one (x : Vec) (h : x ≠ 0) : 1 ≤ (sz x:ℝ) := by
  have t := sz_pos h
  exact_mod_cast (show 1 ≤ sz x by omega)

theorem guard_easy (b : Range q β) (e : (q:ℝ) ≤ C) (s : sz x ≤ (q:ℤ)^2) :
    Guard C β q x := by
  have p := b.pos
  have f : 0 < C := lt_of_lt_of_le (by positivity) e
  have u := b.easy.trans e
  constructor
  · rw [mul_comm]
    exact mul_le_mul u (by exact_mod_cast s) (by exact_mod_cast sz_nonneg x) f.le
  · intro v nv _
    rw [sq]
    exact (mul_le_mul u b.easy (by positivity) f.le).trans
      (le_mul_of_one_le_right (by positivity) (sz_one v nv))
  · intro v nv _
    exact u.trans (le_mul_of_one_le_right f.le (sz_one v nv))
  refine ⟨q, axes p x,?_⟩
  rw [Int.cast_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_right u (by positivity)

structure Budget (m c : ℤ) (C : ℝ) : Prop where
  top : 99*(c:ℝ)^2 ≤ C
  low : 192*(c:ℝ)^4*|(m:ℝ)| ≤ C
  line : 2*|(m:ℝ)| *(c:ℝ)^2 ≤ C

theorem guard_good (r : Range q β) (z : c ≠ 0) (h : m ≠ 0) (cost : Budget m c C)
    (wide : Wide q a b (cutoff β q)) (e : Aligned q c a b x)
    (s : (q:ℤ) ∣ cube x-m) (szx : sz x ≤ 3*q*(c^2*(reach β q:ℤ))) :
    Guard C β q x := by
  have p := r.pos
  have f := r.upper
  let U := (reach β q:ℝ)
  let W := (q:ℝ)^β
  have wp := Real.rpow_pos_of_pos (show 0 < (q:ℝ) by positivity) β
  constructor
  · have v : (sz x:ℝ) ≤ 3*q*((c:ℝ)^2*U) := by unfold U; exact_mod_cast szx
    calc
      _ ≤ 3*q*((c:ℝ)^2*U)*W := mul_le_mul_of_nonneg_right v wp.le
      _ = 3*q*(c:ℝ)^2*(U*W) := by ring
      _ ≤ 3*q*(c:ℝ)^2*(33*q) := mul_le_mul_of_nonneg_left f (by positivity)
      _ = 99*(c:ℝ)^2*q^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right cost.top (by positivity)
  · intro v nv d
    have t := e.tangent_lower z h r.pos r.p r.small wide s nv d
    have t' : (cutoff β q:ℝ)^2 ≤ 48*(c:ℝ)^4*|(m:ℝ)| * q * (sz v:ℝ) := by
      exact_mod_cast t
    have sv := sz_one v nv
    calc
      _ ≤ (2*(cutoff β q:ℝ))^2 := pow_le_pow_left₀ wp.le r.lower _
      _ = 4*(cutoff β q:ℝ)^2 := by ring
      _ ≤ 4*(48*(c:ℝ)^4*|(m:ℝ)| * q * (sz v:ℝ)) :=
        mul_le_mul_of_nonneg_left t' (by positivity)
      _ = 192*(c:ℝ)^4*|(m:ℝ)| * q * (sz v:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost.low
        (by positivity)) (by linarith)
  · intro v nv d
    have t := e.normal_lower z h wide s nv d
    have t' : (cutoff β q:ℝ) ≤ |(m:ℝ)| * (c:ℝ)^2 * (sz v:ℝ) := by exact_mod_cast t
    calc
      _ ≤ _ := r.lower
      _ ≤ 2*(|(m:ℝ)| * (c:ℝ)^2 * (sz v:ℝ)) := mul_le_mul_of_nonneg_left t' (by positivity)
      _ = 2*|(m:ℝ)| * (c:ℝ)^2 * (sz v:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right cost.line (by exact_mod_cast sz_nonneg _)
  · refine ⟨_, e.apply_frame z (tangent_frame p r.h r.p r.small r.enough wide),?_⟩
    push_cast
    rw [mul_assoc]
    calc
      _ ≤ (c:ℝ)^2 * (33*q) := mul_le_mul_of_nonneg_left f (by positivity)
      _ = 33*(c:ℝ)^2*q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [cost.top]) (by positivity)

#print axioms guard_easy
#print axioms guard_good

end Draw

end ThreeCubesResearch.QC
