import Dec27UnscaledPick

/-! The normalized first and second norms and the reciprocal total. -/
noncomputable section
namespace ThreeCubesResearch.Unscaled
open Filter Topology NormGrid
open Dickson (Lead)

def ratio (n d q c l v x t r : ℤ) : ℝ :=
  (x:ℝ)/↑(B n q c l v)*(↑(B n q c l r):ℝ)/↑(q*top d q c l t)*(↑(P c l):ℝ)

def coords (n d q c l v x y t : ℤ) : ℝ × ℝ × ℝ :=
  (ratio n d q c l v x t t,ratio n d q c l (-v) y t (-t),
   (↑(P c l):ℝ)/↑(q*top d q c l t))

variable {n m d q c l G t₀ a b e f v x y t S : ℤ}

private theorem first {T : ℕ → ℤ} (H : Chart n m d q c l G t₀ a b e f)
    (F : Lead 6 (fun i => B n q c l (T i)) ((h n q c l)^3))
    (v x : ℤ) :
    Tendsto (fun i : ℕ => ratio n d q c l v x i (T i)) atTop
      (𝓝 (lim n d q c l v x)) := by
  have k := F.ratio (lead_total d q c l) H.nonzero.1
  have k' := (k.const_mul ((x:ℝ)/↑(B n q c l v))).mul_const (↑(P c l):ℝ)
  simpa only [lim,rate,ratio,Int.cast_pow,div_eq_mul_inv,mul_assoc,_root_.mul_comm,mul_left_comm] using k'

theorem Chart.converge (H : Chart n m d q c l G t₀ a b e f) (v x y : ℤ) :
    Tendsto (fun i : ℕ => coords n d q c l v x y i) atTop
      (𝓝 (lim n d q c l v x,lim n d q c l (-v) y,0)) := by
  have k := (Lead.small (P c l) (by decide : 6≠0)).ratio (lead_total d q c l) H.nonzero.1
  rw [Int.cast_zero,zero_div] at k
  have u : Lead 6 (fun i => B n q c l i) ((h n q c l)^3) := by
    simpa using lead_side n q c l 1 0
  have w : Lead 6 (fun i => B n q c l (-i)) ((h n q c l)^3) := by
    simpa using lead_other n q c l 1 0
  exact (first H u v x).prodMk_nhds ((first H w (-v) y).prodMk_nhds k)

private theorem ratio_eq {r z : ℤ}
    (np : P c l ≠ 0) (nb : B n q c l v≠0)
    (ht : P c l*S=q*top d q c l t) (hx : B n q c l v*z=x*B n q c l r) :
    ratio n d q c l v x t r=(z:ℝ)/S := by
  have up : (↑(P c l):ℝ)≠0 := by exact_mod_cast np
  have ub : (↑(B n q c l v):ℝ)≠0 := by exact_mod_cast nb
  have h := congrArg (Int.cast (R:=ℝ)) hx
  rw [Int.cast_mul,Int.cast_mul] at h
  unfold ratio
  rw [←ht,Int.cast_mul,div_mul_eq_mul_div (x:ℝ),←h,mul_div_cancel_left₀ _ ub]
  by_cases u : S=0
  · simp [u]
  have uS : (S:ℝ)≠0 := by exact_mod_cast u
  field_simp

theorem Row.coords_eq {A D C : Vec ℤ} (o : Row n m d q c l v x y t S A D C)
    (p : Pair n m q c l G a b e f v x y) (np : P c l ≠ 0) :
    coords n d q c l v x y t = ((↑(N n A):ℝ)/S,(↑(N n D):ℝ)/S,(1:ℝ)/S) := by
  have u := p.period_ne
  have nb := left_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul u))
  have nc := left_ne_zero_of_mul (right_ne_zero_of_mul u)
  unfold coords
  rw [ratio_eq np nb o.total o.fst,ratio_eq np nc o.total o.snd,←o.total,Int.cast_mul]
  have up : (↑(P c l):ℝ)≠0 := by exact_mod_cast np
  rw [show (↑(P c l):ℝ)/(↑(P c l)*S)=(1:ℝ)/S by
    simpa using (mul_div_mul_left (1:ℝ) (S:ℝ) up)]

#print axioms Chart.converge
#print axioms Row.coords_eq
end ThreeCubesResearch.Unscaled
