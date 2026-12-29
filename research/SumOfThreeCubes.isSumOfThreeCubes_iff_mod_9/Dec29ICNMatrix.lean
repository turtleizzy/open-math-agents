import Dec29ICNSmall

/-! Integer matrices acting on one fixed vector modulo a common divisor. -/
namespace ThreeCubesResearch.ICN
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
  {m : ℕ} {w : I → ZMod m} {M N : Matrix I I ℤ}
  {A B x y : ℤ}

def Fits (w : I → ZMod m) (x : ℤ) (M : Matrix I I ℤ) : Prop :=
  (Int.castRingHom (ZMod m)).mapMatrix M *ᵥ w = (x:ZMod m) • w

def Cap (A : ℤ) (M : Matrix I I ℤ) : Prop := ∀ i j, |M i j| ≤ A

theorem Fits.sub (u : Fits w x M) (v : Fits w y N) : Fits w (x-y) (M-N) := by
  unfold Fits at *
  rw [map_sub,sub_mulVec,u,v,Int.cast_sub,sub_smul]

theorem Fits.mul (u : Fits w x M) (v : Fits w y N) : Fits w (x*y) (M*N) := by
  unfold Fits at *
  rw [map_mul,←mulVec_mulVec,v,mulVec_smul,u,smul_smul,mul_comm (y:ZMod m),Int.cast_mul]

theorem Fits.smul (u : Fits w x M) (a : ℤ) : Fits w (a*x) (a • M) := by
  unfold Fits at *
  rw [map_zsmul,smul_mulVec,u,←Int.cast_smul_eq_zsmul (ZMod m),smul_smul,Int.cast_mul]

theorem Fits.det_dvd (u : Fits w 0 M) {i : I} (hw : w i = 1) : (m:ℤ) ∣ M.det := by
  let h := Int.castRingHom (ZMod m)
  have t : h.mapMatrix M *ᵥ w = 0 := by simpa [Fits,h] using u
  have k := congrArg ((h.mapMatrix M).adjugate.mulVec) t
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at k
  have z := congrFun k i
  rw [Pi.smul_apply,hw,smul_eq_mul,mul_one,Pi.zero_apply,←RingHom.map_det] at z
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd M.det m).mp z

omit [Fintype I] [DecidableEq I] in
theorem Cap.mono (a : Cap A M) (h : A ≤ B) : Cap B M :=
  fun i j => (a i j).trans h

omit [Fintype I] [DecidableEq I] in
theorem Cap.sub (a : Cap A M) (b : Cap B N) : Cap (A+B) (M-N) := by
  intro i j
  rw [Matrix.sub_apply]
  exact (abs_sub _ _).trans (add_le_add (a _ _) (b _ _))

omit [Fintype I] [DecidableEq I] in
theorem Cap.smul (a : Cap A M) (t : ℤ) : Cap (|t| * A) (t • M) := by
  intro i j
  rw [Matrix.smul_apply,zsmul_eq_mul,Int.cast_id,abs_mul]
  exact mul_le_mul_of_nonneg_left (a i j) (abs_nonneg t)

omit [DecidableEq I] in
theorem sum_prod_bound {f g : I → ℤ} (a : ∀ i, |f i| ≤ A) (b : ∀ i, |g i| ≤ B) :
    |∑ i, f i * g i| ≤ Fintype.card I * (A*B) := by
  have h : ∀ i ∈ (Finset.univ : Finset I), |f i * g i| ≤ A*B := by
    intro i _
    rw [abs_mul]
    exact mul_le_mul (a _) (b _) (abs_nonneg _) ((abs_nonneg _).trans (a i))
  have t := Finset.sum_le_card_nsmul _ _ _ h
  rw [Finset.card_univ,nsmul_eq_mul] at t
  exact (Finset.abs_sum_le_sum_abs _ _).trans t

omit [DecidableEq I] in
theorem Cap.mul (a : Cap A M) (b : Cap B N) :
    Cap (Fintype.card I * (A*B)) (M*N) := by
  intro i j
  rw [mul_apply]
  exact sum_prod_bound (fun k => a i k) (fun k => b k j)

theorem Cap.ne_det (a : Cap A M) (h : Fintype.card I * A < |x|) :
    (x • (1:Matrix I I ℤ) - M).det ≠ 0 := by
  intro e
  obtain ⟨v,vn,vz⟩ := exists_mulVec_eq_zero_iff.mpr e
  have hv : ∃ i, v i ≠ 0 := by
    by_contra! he
    exact vn (funext he)
  obtain ⟨j,hj⟩ := hv
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun k => |v k|) ⟨j,Finset.mem_univ _⟩
  have vp := (abs_pos.mpr hj).trans_le (hi j (Finset.mem_univ _))
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at vz
  have f := congrFun vz i
  rw [Pi.smul_apply,zsmul_eq_mul,Int.cast_id] at f
  have b : |(M *ᵥ v) i| ≤ Fintype.card I * (A * |v i|) :=
    sum_prod_bound (fun k => a i k) (fun k => hi k (Finset.mem_univ _))
  rw [←f,abs_mul,←mul_assoc] at b
  exact (mul_lt_mul_of_pos_right h vp).not_ge b

theorem Fits.bound (u : Fits w x M) {i : I} (hw : w i = 1)
    (a : Cap A M) (h : Fintype.card I * A < |x|) :
    (m:ℤ) ≤ (Fintype.card I).factorial * (|x|+A) ^ Fintype.card I := by
  have h1 : Fits w 1 (1:Matrix I I ℤ) := by simp [Fits]
  have hd : Fits w 0 (x • (1:Matrix I I ℤ) - M) := by simpa using (h1.smul x).sub u
  have hc : Cap 1 (1:Matrix I I ℤ) := by
    intro i j
    simp [one_apply]
    split <;> simp
  have hb := (hc.smul x).sub a
  rw [mul_one] at hb
  have hm := Matrix.det_le (abv:=AbsoluteValue.abs) (A:=x • (1:Matrix I I ℤ)-M)
    (x:=|x|+A) hb
  rw [nsmul_eq_mul] at hm
  apply le_trans _ hm
  exact Int.le_of_dvd (abs_pos.mpr (a.ne_det h)) (by
    change (m:ℤ) ∣ |(x • (1:Matrix I I ℤ) - M).det|
    rw [dvd_abs]
    exact hd.det_dvd hw)

#print axioms Fits.bound
#print axioms Fits.mul
#print axioms Fits.smul
#print axioms Cap.mul
end ThreeCubesResearch.ICN
