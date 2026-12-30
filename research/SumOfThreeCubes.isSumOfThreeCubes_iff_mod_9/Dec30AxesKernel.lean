import Dec30AxesGood

/-! Normalize the two residues and find a short vector in the resulting kernel. -/
namespace ThreeCubesResearch.Axes

open Finset

def Kernel (a b B x y : ℤ) := B∣x*b-y*a

theorem pigeon (B : ℕ) (p : 0< B) (a b : ℤ) :
    ∃ m j : ℤ, (m≠0 ∨ j≠0) ∧ |m|≤(B:ℤ) ∧ |j|≤(B:ℤ) ∧ Kernel a b (↑(B*B:ℕ):ℤ) m j := by
  let v := (B:ℤ)*B
  have w : 0< v := by unfold v;positivity
  let S := Icc (0:ℤ) (B:ℤ)
  let H := Ico (0:ℤ) v
  let f (x : ℤ × ℤ) := x.1*b-x.2*a
  have size : H.card < (S ×ˢ S).card := by
    unfold H S
    rw [card_product,Int.card_Icc,Int.card_Ico]
    apply Int.ofNat_lt.mp
    rw [Nat.cast_mul,sub_zero,sub_zero,Int.toNat_of_nonneg w.le,
      Int.toNat_of_nonneg (by positivity)]
    unfold v
    nlinarith
  have mem (x : ℤ × ℤ) : f x % v ∈ H := by
    have t := Int.emod_lt (f x) w.ne'
    rw [Int.natAbs_of_nonneg w.le] at t
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ w.ne',t⟩
  obtain ⟨x,hx,y,hy,ne,s⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun x => f x % v) size (fun t _ => mem t)
  simp only [mem_product,S,mem_Icc] at hx hy
  refine ⟨x.1-y.1,x.2-y.2,?_,abs_le.mpr (by omega),abs_le.mpr (by omega),?_⟩
  · by_contra! e
    exact ne (Prod.ext (sub_eq_zero.mp e.1) (sub_eq_zero.mp e.2))
  · have d : v∣f x-f y := Int.modEq_iff_dvd.mp (show f y ≡ f x [ZMOD v] from s.symm)
    unfold Kernel
    rw [Nat.cast_mul,show (x.1-y.1)*b-(x.2-y.2)*a=f x-f y by unfold f;ring]
    exact d

variable {a b B x y u v : ℤ}

theorem Kernel.plus (l : Kernel a b B x y) (r : Kernel a b B u v) (k : ℤ) :
    Kernel a b B (x+k*u) (y+k*v) := by
  unfold Kernel
  rw [show (x+k*u)*b-(y+k*v)*a=x*b-y*a+k*(u*b-v*a) by ring]
  exact dvd_add l (dvd_mul_of_dvd_right r k)

theorem normalize_pair (x y : ℤ) : ∃ d a b : ℤ, IsCoprime a b ∧ x=d*a ∧ y=d*b := by
  by_cases h : x≠0 ∨ y≠0
  · obtain ⟨d,a,b,_,k,f,g⟩ := primitive h
    exact ⟨d,a,b,k,f,g⟩
  push Not at h
  exact ⟨0,1,0,isCoprime_one_left,by simp [h.1],by simp [h.2]⟩

theorem bound_by_product {d R : ℤ} (w : d≠0) (l : |d*x|≤ R) : |x|≤ R := by
  rw [abs_mul] at l
  exact (le_mul_of_one_le_left (abs_nonneg x) (show 1≤ |d| from abs_pos.mpr w)).trans l

#print axioms pigeon
#print axioms normalize_pair

end ThreeCubesResearch.Axes
