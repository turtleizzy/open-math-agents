import Dec30SCritMove

/-! Gradient-line and tangent congruences. The three changes of
Dec30SCritTail work at arbitrary base moduli, including repeated primes. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh

variable {P x u v w : Vec} {g D q a : ℤ}

/-- Integral gradient-line lattice before normalization. -/
def Ray (P : Vec) (q : ℤ) (x : Vec) : Prop :=
  ∃ a : ℤ, ∃ w : Vec, x = a • P + q • w

/-- Integral tangent lattice before normalization. -/
def Tan (P : Vec) (q : ℤ) (x : Vec) : Prop := q ∣ dot x P

theorem dot_add (a : ℤ) (u v w : Vec) :
    dot (u + a • v) w = dot u w + a * dot v w := by simp [dot]; ring

theorem dot_sc (a : ℤ) (u v : Vec) :
    dot (a • u) v = a * dot u v := by simp [dot]; ring

theorem ray_stable (P : Vec) (q : ℤ) : Stable (Ray P q) := by
  rintro x y ⟨a,u,rfl⟩ ⟨b,v,rfl⟩ c
  exact ⟨a+c*b,u+c • v,by ext i; simp; ring⟩

theorem tan_stable (P : Vec) (q : ℤ) : Stable (Tan P q) := by
  intro x y hx hy a
  unfold Tan at *
  rw [dot_add]
  exact dvd_add hx (dvd_mul_of_dvd_right hy _)

theorem Ray.down (h : Ray P (q*D) x) : Ray P q x := by
  obtain ⟨a,w,rfl⟩ := h
  exact ⟨a,D • w,by rw [smul_smul]⟩

theorem Ray.up (D : ℤ) (h : Ray P q x) : Ray P (q*D) (D • x) := by
  obtain ⟨a,w,rfl⟩ := h
  exact ⟨D*a,w,by rw [smul_add,smul_smul,smul_smul,mul_comm D q]⟩

theorem Tan.down (h : Tan P (q*D) x) : Tan P q x :=
  (dvd_mul_right _ _).trans h

theorem Tan.up (D : ℤ) (h : Tan P q x) : Tan P (q*D) (D • x) := by
  unfold Tan at *
  rw [dot_sc, mul_comm D]
  exact mul_dvd_mul_right h D

theorem Tan.cancel (pd : D ≠ 0) (h : Tan P (q*D) (D • x)) : Tan P q x := by
  unfold Tan at *
  rw [dot_sc,mul_comm D] at h
  exact (mul_dvd_mul_iff_right pd).mp h

theorem First.not_factor {L : Vec → Prop} (f : First L u) (h : L v)
    (e : u = a • v) (k : 1 < a) : False := by
  have n : v ≠ 0 := fun z => f.ne (by rw [e,z,smul_zero])
  have t := f.shortest v h n
  rw [e,sc_sz,abs_of_pos (by omega)] at t
  exact (lt_mul_of_one_lt_left (sz_pos n) k).not_ge t

theorem First.ray_coprime (f : First (Ray P q) u)
    (e : u = a • P + (q*D) • w) : IsCoprime a D := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd'
  intro p prime da dd
  obtain ⟨c,ec⟩ := Int.natCast_dvd.mpr da
  obtain ⟨b,eb⟩ := Int.natCast_dvd.mpr dd
  have x : Ray P q (c • P + q • (b • w)) := ⟨c,_,rfl⟩
  apply False.elim
  apply f.not_factor (a:=(p:ℤ)) x _ (by exact_mod_cast prime.one_lt)
  rw [e,ec,eb]
  ext i; simp; ring

theorem First.tan_coprime (f : First (Tan P (q*D)) (D • v))
    (e : dot v P = q*a) : IsCoprime a D := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd'
  intro p prime da dd
  obtain ⟨c,ec⟩ := Int.natCast_dvd.mpr da
  obtain ⟨b,eb⟩ := Int.natCast_dvd.mpr dd
  have x : Tan P (q*D) (b • v) := by
    unfold Tan
    rw [dot_sc,e,ec,eb]
    exact ⟨c,by ring⟩
  apply False.elim
  exact f.not_factor (a:=(p:ℤ)) x (by rw [eb,smul_smul]) (by exact_mod_cast prime.one_lt)

/-- Inserting matching primes increases the gradient gap. -/
theorem ray_strong (pd : 0 < D) (f : Gap (Ray P q) u g) (m : Ray P (q*D) u) :
    Gap (Ray P (q*D)) u (D*(g-1)) := by
  refine f.strong (ray_stable _ _) pd (show (0:ℤ)<1 by decide) m (one_smul ℤ _) ?_
    (fun y hy => by rw [one_smul]; exact hy.down)
  obtain ⟨a,w,e⟩ := m
  obtain ⟨b,c,bc⟩ := f.toFirst.ray_coprime e
  rintro _ ⟨d,v,rfl⟩
  refine ⟨d*b,(d*c) • P + q • (v + (-(d*b)) • w),⟨d*c,_,rfl⟩,?_⟩
  rw [e]
  ext i; simp
  linear_combination -d * P i * bc

/-- Deleting nonmatching primes increases the tangent gap. -/
theorem tan_strong (pd : 0 < D) (f : Gap (Tan P (q*D)) (D • v) g) :
    Gap (Tan P q) v (D*(g-1)) := by
  have m := f.mem.cancel pd.ne'
  refine f.strong (tan_stable _ _) pd pd m rfl ?_ (fun y hy => hy.up D)
  obtain ⟨a,e⟩ := m
  obtain ⟨b,c,bc⟩ := f.toFirst.tan_coprime e
  rintro y ⟨d,k⟩
  refine ⟨d*b,y+(-(d*b)) • v,?_,?_⟩
  · unfold Tan
    rw [dot_add,k,e]
    exact ⟨d*c,by linear_combination -q*d*bc⟩
  · ext i; simp; ring

theorem ray_reverse (pd : 0 < D) (f : Gap (Ray P (q*D)) u g)
    (e : D < g) (w : First (Ray P q) v) : cross u v = 0 :=
  f.retain (show (0:ℤ)<1 by decide) pd (by simpa) (by rw [one_smul]; exact f.mem.down)
    (fun _ hy => hy.up D) w

theorem tan_reverse (pd : 0 < D) (f : Gap (Tan P q) u g)
    (e : D < g) (w : First (Tan P (q*D)) v) : cross u v = 0 :=
  f.retain pd (show (0:ℤ)<1 by decide) (by simpa) (f.mem.up D)
    (fun _ hy => by rw [one_smul]; exact hy.down) w

#print axioms First.ray_coprime
#print axioms First.tan_coprime
#print axioms ray_strong
#print axioms tan_strong
#print axioms ray_reverse
#print axioms tan_reverse

end ThreeCubesResearch.SCrit
