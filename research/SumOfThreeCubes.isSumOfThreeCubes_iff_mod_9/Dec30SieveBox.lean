import Dec30SieveCycle

/-! An explicit upper bound on a rectangle by complete periods and two residual strips. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

theorem whole {F : ℕ → ℝ} (c : ∀ a b, a ≡ b [MOD p] → F a=F b) (k : ℕ) :
    ∑ a ∈ range (k*p), F a=(k:ℝ)*∑ a ∈ range p, F a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    apply sum_congr rfl
    intro x _
    exact c _ _ (by simp [Nat.ModEq, Nat.add_comm])

theorem box_whole (c : Cycle p f) (i j : ℕ) :
    box (i*p) (j*p) f = (i:ℝ)*j*box p p f := by
  have v (a : ℕ) : ∑ b ∈ range (j*p), f (a,b)=j*∑ b ∈ range p, f (a,b) :=
    whole (F:=fun b => f (a,b)) (fun b d h => c _ _ _ _ .rfl h) _
  have h := whole (F:=fun x => ∑ y ∈ range p, f (x,y)) (p:=p)
    (fun x u a => sum_congr rfl fun y _ => c x y u y a .rfl) i
  unfold box
  simp_rw [v]
  rw [← Finset.mul_sum,h]
  ring

theorem strip {F : ℕ → ℝ} {B : ℝ} (b : 0≤ B) (h : ∀ a, F a≤ B)
    (p m : ℕ) (hp : 0< p) :
    ∑ a ∈ range m, F a ≤ (∑ a ∈ range (m/p*p), F a)+p*B := by
  conv_lhs => rw [← Nat.div_add_mod' m p]
  rw [Finset.sum_range_add]
  apply add_le_add le_rfl
  refine (sum_le_sum (g:=fun _ => B) fun x _ => h _).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt m hp).le) b

theorem upper {B : ℝ} (hp : 0< p) (c : Cycle p f) (pos : 0≤ mean p f)
    (b : 0≤ B) (h : ∀ x, f x≤ B) (m n : ℕ) :
    box m n f ≤ (m:ℝ)*n*mean p f + ((m:ℝ)+n)*p*B := by
  have i : ((m/p*p:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.div_mul_le_self m p
  have j : ((n/p*p:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n p
  have t : box (m/p*p) (n/p*p) f ≤ (m:ℝ)*n*mean p f := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul i j (by positivity)
      (by positivity)) pos)
    rw [box_whole c,Nat.cast_mul,Nat.cast_mul,mean]
    exact le_of_eq (by field_simp)
  have row (a : ℕ) : ∑ b ∈ range n, f (a,b)≤ n*B := by
    simpa using sum_le_sum (s:=range n) (g:=fun _ => B) (f:=fun y => f (a,y)) (fun y _ => h _)
  have l := strip (by positivity) row p m hp
  have u := sum_le_sum (s:=range (m/p*p)) fun a _ =>
    strip (F:=fun y => f (a,y)) b (fun y => h _) p n hp
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at u
  unfold box at t ⊢
  linarith only [t,l,u,mul_le_mul_of_nonneg_right i (show 0≤(p:ℝ)*B by positivity)]

#print axioms upper

end

end ThreeCubesResearch.Sieve
