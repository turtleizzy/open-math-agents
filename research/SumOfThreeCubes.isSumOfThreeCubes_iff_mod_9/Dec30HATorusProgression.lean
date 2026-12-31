import Dec30HATorusKernel

/-! A missing neighborhood on the progression forces a nonzero short integer relation. -/
namespace ThreeCubesResearch.HA.Torus

open Finset AddChar ZMod
open scoped Classical
set_option maxHeartbeats 1400000
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]
variable {B M H L K t m i j N d r a b : ℕ}

variable [NeZero B]

def phase (B L M : ℕ) [NeZero B] (a : α → ℤ) (u : Draw α t N) (v : Code α t N)
    (j : ℕ) := wave B ((1+M*(L+j):ℕ)*(freq a (code u)-freq a v))

theorem phase_small {a : α → ℤ} {M L K : ℕ} {i : α}
    (h : (B:ℤ) < K*|rem B ((1+M*(L+j):ℕ)*a i)|)
    (v : Code α t (K^2)) :
    (K:ℝ)^t * ‖∑ u : Draw α t (K^2),phase B L M a u v j‖ ≤
      Fintype.card (Draw α t (K^2)) := by
  let g : ℤ := (1+M*(L+j):ℕ)
  let b (i) := g*a i
  have f (u : Draw α t (K^2)) :
      phase B L M a u v j = wave B (freq b (code u)) * wave B (-(g*freq a v)) := by
    have y : g*freq a (code u) = freq b (code u) := by
      unfold freq b
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    unfold phase
    change wave B (g*_) = _
    rw [mul_sub,y,sub_eq_add_neg,wave_add]
  simp_rw [f]
  rw [←sum_mul,norm_mul,wave_norm,mul_one]
  exact kernel_small b i h t

theorem phase_off {a : α → ℤ} {M L K : ℕ} {u : Draw α t (K^2)} {v : Code α t (K^2)}
    (h : (B:ℤ)*K^t < L*|rem B (M*(freq a (code u)-freq a v))|) :
    (K:ℝ)^t * ‖∑ j ∈ range L,phase B L M a u v j‖ ≤ L := by
  let d := freq a (code u)-freq a v
  let r := (M:ℤ)*d
  let c := (1+(M:ℤ)*L)*d
  have f (j : ℕ) : phase B L M a u v j = wave B c * wave B (j*r) := by
    rw [←wave_add]
    unfold phase
    congr 1
    change ((1+M*(L+j):ℕ):ℤ)*d=_
    unfold c r
    push_cast
    ring
  simp_rw [f]
  rw [←mul_sum,norm_mul,wave_norm,one_mul]
  have h' : (B:ℝ)*K^t < L*|(rem B r:ℝ)| := by exact_mod_cast h
  have x : 0 < |(rem B r:ℝ)| := pos_of_mul_pos_right
    (lt_of_le_of_lt (by positivity) h') (by positivity)
  apply le_of_mul_le_mul_right _ x
  have v := mul_le_mul_of_nonneg_right (run_bound B L r)
    (show (0:ℝ) ≤ K^t by positivity)
  change (K:ℝ)^t*‖run B L r‖*|(rem B r:ℝ)| ≤ _
  linarith only [v,h',show (0:ℝ) ≤ (B:ℝ)*K^t by positivity]

theorem split (a : α → ℤ) (lp : 0 < L) (M : ℕ)
    (K : ℕ) (b : 4*Fintype.card α+4 ≤ K) :
    (∃ j < L, ∀ i, K*|rem B ((1+M*(L+j):ℕ)*a i)| ≤ (B:ℤ)) ∨
    (∃ v : α → ℤ, (∃ i,v i≠0) ∧ (∀ i, |v i| ≤ (K:ℤ)^3) ∧
      (L:ℤ)*|rem B (M*(∑ i, v i*a i))| ≤ (B:ℤ)*K^(4*Fintype.card α+1)) := by
  let m := Fintype.card α
  let t := 4*m+1
  have kp : 0 < K := by omega
  have tp : t+1 ≤ K := by unfold t m;omega
  have z : t*K^2+1 ≤ K^3 := by
    have s := Nat.mul_le_mul_right (K^2) tp
    rw [add_mul,one_mul] at s
    rw [pow_succ' K 2]
    have : 0 < K^2 := by positivity
    omega
  have co : 2*Fintype.card (Code α t (K^2)) < K^t := by
    rw [Fintype.card_fun,Fintype.card_fin]
    have h := Nat.pow_le_pow_left z m
    apply (Nat.mul_le_mul_left 2 h).trans_lt
    rw [←pow_mul,show t=4*m+1 by rfl,pow_succ,mul_comm _ K]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega : 2 < K)
      (Nat.pow_le_pow_right kp (by omega)) (by positivity)
  by_cases v : ∃ j < L, ∀ i, K*|rem B ((1+M*(L+j):ℕ)*a i)| ≤ (B:ℤ)
  · exact Or.inl v
  push Not at v
  right
  by_contra! no
  have off (u : Draw α t (K^2)) (w : Code α t (K^2)) (e : w≠code u) :
      (K:ℝ)^t * ‖∑ j ∈ range L,phase B L M a u w j‖ ≤ L := by
    let f (i : α) : ℤ := (code u i).val - (w i).val
    have ne : ∃ i,f i≠0 := by
      by_contra! y
      apply e
      funext i
      have h := y i
      unfold f at h
      exact Fin.ext (by omega)
    have l (i) : |f i| ≤ (K:ℤ)^3 := by
      have y := (code u i).isLt
      have g := (w i).isLt
      unfold f Code at *
      rw [←Nat.cast_pow, abs_le]
      omega
    have g := no f ne l
    have q : freq a (code u)-freq a w = ∑ i,f i*a i := by
      simp only [freq,f,sub_mul,sum_sub_distrib]
    exact phase_off (by rw [q];exact g)
  have small (w : Code α t (K^2)) (j) (y : j < L) : (K:ℝ)^t * ‖∑ u : Draw α t (K^2),phase B L M a u w j‖ ≤ Fintype.card (Draw α t (K^2)) := by
    obtain ⟨i,h⟩ := v j y
    exact phase_small (t:=t) h w
  let _ : NeZero (K^2) := ⟨by positivity⟩
  have le := match_count code (phase B L M a) ((K:ℝ)^t) (by positivity)
    (by intro u j;simp [phase,wave_zero]) small off lp
  exact co.not_ge (by exact_mod_cast le)

#print axioms split

end
end ThreeCubesResearch.HA.Torus
