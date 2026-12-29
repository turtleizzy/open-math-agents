import Dec29FXMeshLattice

/-! Escape any plane with a short vector of the line lattice. -/
namespace ThreeCubesResearch.FX.Mesh

open ThreeCubesResearch.Stride

variable {q : ℕ} {a b D K L : ℤ}

theorem sep_size (h : separated q a b D) (hd : 0 < D)
    (hl : L^3 ≤ 8*(q:ℤ)) (lp : 1 ≤ L)
    {v : Vec} (m : line q a b v) (n : v ≠ 0) : L^2 ≤ 4*D*sz v := by
  have p := sz_pos n
  apply (pow_le_pow_iff_left₀ (sq_nonneg L) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  have sq := pow_le_pow_left₀ (by positivity) hl 2
  linarith [h v m n]

theorem cyclic_dot (u v : Vec) (i : Fin 3) :
    dot u v=u i*v i+u (i+1)*v (i+1)+u (i+2)*v (i+2) := by
  unfold dot
  fin_cases i
  · rfl
  · change _ = u 1*v 1 + u 2*v 2 + u 0*v 0
    ring
  · change _ = u 2*v 2 + u 0*v 0 + u 1*v 1
    ring

theorem proj_small {n v : Vec} (hn : n ≠ 0) (hd : 0 < D) {i : Fin 3}
    (big : |n i|=sz n) (e : dot n v=0)
    (x : 8*D*|v (i+1)| < L^2) (y : 8*D*|v (i+2)| < L^2) :
    4*D*sz v < L^2 := by
  rw [cyclic_dot _ _ i] at e
  have ne := sz_pos hn
  have s : sz n * |v i| ≤ sz n * (|v (i+1)| + |v (i+2)|) := by
    rw [mul_add,←big,←abs_mul,show n i*v i= -(n (i+1)*v (i+1)+n (i+2)*v (i+2)) by
      linarith,abs_neg,big]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (coord _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (coord _ _) (abs_nonneg _))
  have h := bound (u:=v) (R:=|v (i+1)|+|v (i+2)|) (by
    intro j
    have t : j=i ∨ j=i+1 ∨ j=i+2 := by fin_cases i <;> fin_cases j <;> decide
    rcases t with rfl|rfl|rfl
    · exact le_of_mul_le_mul_left s ne
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*D)).trans_lt (by linarith)

def bin (D L x : ℤ) : ℤ := (8*D*x)/(L^2)

theorem bin_bounds (hd : 0 < D) (lp : 1 ≤ L) {x : ℤ} (hx : 0 ≤ x) (hy : x ≤ K*L^2) :
    0 ≤ bin D L x ∧ bin D L x ≤ 8*D*K := by
  unfold bin
  have h : 0 < L^2 := by positivity
  refine ⟨Int.ediv_nonneg (by positivity) h.le,(Int.ediv_le_iff_le_mul h).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_left hy (by positivity : (0:ℤ) ≤ 8*D)]

theorem bin_eq (hd : 0 < D) (lp : 1 ≤ L) {x y : ℤ}
    (h : bin D L x=bin D L y) : 8*D*|x-y| < L^2 := by
  have p : 0 < L^2 := by positivity
  have lo (x : ℤ) : bin D L x*L^2 ≤ 8*D*x := Int.ediv_mul_le _ p.ne'
  have hi (x : ℤ) : 8*D*x < (bin D L x+1)*L^2 := Int.lt_ediv_add_one_mul_self _ p
  rw [←abs_of_pos (by positivity : 0 < 8*D),← abs_mul]
  have a := lo x
  have b := hi x
  rw [h] at a b
  exact abs_lt.mpr ⟨by linarith [hi y],by linarith [lo y]⟩

def G (D : ℤ) := 100*D^2

theorem bin_card (hd : 0 < D) (lp : 1 ≤ L) (lo : (q:ℤ) ≤ L^3) :
    (q:ℤ)^2 * (8*D*G D+1)^2 < (G D * L^2 + 1)^3 := by
  have p : 1 ≤ D^3 := one_le_pow₀ (by omega)
  have b : (8*D*G D+1)^2 < G D^3 := by
    have h : 8*D*G D+1 < 900*D^3 := by unfold G;linarith
    have k := pow_lt_pow_left₀ h (by unfold G;positivity) (by decide : (2:ℕ) ≠ 0)
    unfold G at *
    linarith [show (0:ℤ) < D^6 by positivity]
  have big : 0 < L^3 := by positivity
  have h := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (pow_le_pow_left₀
    (by positivity) lo 2) b (sq_nonneg _) (by positivity)
  apply h.trans
  rw [show (L^3)^2*G D^3 = (G D * L^2)^3 by ring]
  exact pow_lt_pow_left₀ (by omega) (by unfold G;positivity) (by decide)

abbrev Grid (H : ℤ) := Fin 3 → Fin (H+1).toNat

def point {H : ℤ} (x : Grid H) : Vec := fun i => (x i).val

theorem escape [NeZero q] (h : separated q a b D) (hd : 0 < D)
    (lp : 1 ≤ L) (lo : (q:ℤ) ≤ L^3) (hi : L^3 ≤ 8*(q:ℤ))
    (n : Vec) (hn : n ≠ 0) :
    ∃ v, line q a b v ∧ sz v ≤ G D * L^2 ∧ dot n v ≠ 0 := by
  let H := G D*L^2
  let M := 8*D*G D
  have hp : 0 < H := by unfold H G;positivity
  have mp : 0 < M := by unfold M G;positivity
  obtain ⟨i,big⟩ := max_coord n
  have in_box (x : Grid H) (j : Fin 3) : 0 ≤ point x j ∧ point x j ≤ H := by
    have t := (x j).isLt
    unfold point
    omega
  let f : Grid H → Fin 3 → Fin (M+1).toNat := fun x j =>
    ⟨(bin D L (point x j)).toNat,by
      have t : bin D L (point x j) ≤ M :=
        (bin_bounds hd lp (in_box x j).1 (in_box x j).2).2
      omega⟩
  let g : Grid H → ZMod q × ZMod q × Fin (M+1).toNat × Fin (M+1).toNat :=
    fun x => ((tag q a b (point x)).1,(tag q a b (point x)).2,f x (i+1),f x (i+2))
  have coll : ¬Function.Injective g := by
    intro inj
    have t := Int.ofNat_le.mpr (Fintype.card_le_of_injective g inj)
    simp only [Grid,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,ZMod.card,
      Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg (by omega : 0 ≤ M+1),
      Int.toNat_of_nonneg (by omega : 0 ≤ H+1)] at t
    have small : (q:ℤ)^2*(M+1)^2 < (H+1)^3 := bin_card hd lp lo
    linarith
  unfold Function.Injective at coll
  push Not at coll
  obtain ⟨x,y,eq,ne⟩ := coll
  have v : point x - point y ≠ 0 := by
    intro h0
    have p := sub_eq_zero.mp h0
    apply ne
    ext j
    exact_mod_cast (show ((x j).val:ℤ)=((y j).val:ℤ) from congrFun p j)
  simp only [g,Prod.mk.injEq] at eq
  have m : line q a b (point x-point y) := by
    rw [line,tag_sub]
    exact sub_eq_zero.mpr (Prod.ext eq.1 eq.2.1)
  have small (j : Fin 3) (t : f x j=f y j) : 8*D*|(point x-point y) j| < L^2 := by
    have p := congrArg Fin.val t
    change (bin D L (point x j)).toNat=(bin D L (point y j)).toNat at p
    have qx := (bin_bounds hd lp (in_box x j).1 (in_box x j).2).1
    have qy := (bin_bounds hd lp (in_box y j).1 (in_box y j).2).1
    exact bin_eq hd lp (show bin D L (point x j)=bin D L (point y j) by omega)
  refine ⟨_,m,bound ?_,fun e => (sep_size h hd hi lp m v).not_gt
    (proj_small hn hd big e (small _ eq.2.2.1) (small _ eq.2.2.2))⟩
  intro j
  change |point x j-point y j| ≤ H
  have a1 := in_box x j
  have a2 := in_box y j
  exact abs_le.mpr (by omega)

#print axioms escape

end ThreeCubesResearch.FX.Mesh
