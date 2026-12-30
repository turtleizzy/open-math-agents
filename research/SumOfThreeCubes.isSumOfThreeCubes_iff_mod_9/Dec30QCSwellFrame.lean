import Dec30QCSwellLattice

/-! The shortest tangent vector and three independent tangent vectors from separation of the normal line. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open Draw (slice slot nearby slice_pos least_grid box_cross escape_grid cross_identity same_max)
variable {u n₀ : Vec}

theorem smallest_upper (hq : 0 < q) (l : Narrowest q U u)
    (h : 0 ≤ H) (big : (q:ℤ) < (H+1)^3) : sz u ≤ H := by
  have s : slice H (H+1)=1 := by
    simp [slice, Int.ediv_eq_zero_of_lt h (by omega : H < H+1)]
  obtain ⟨x,y,ne,mem,sm,_⟩ := collision hq U h
    (by omega : 0 < H+1) 0 (fun _ => ()) (by simpa [s] using big)
  exact (l.2.2 _ mem ne).trans sm

theorem smallest_lower (hq : 0 < q) (l : Narrowest q U u)
    (d : 0 < D) (small : D^3 ≤ (q:ℤ)^2)
    (wide : Limited q U D) : D^2 ≤ 16*(q:ℤ)*sz u := by
  by_contra! big
  let H := (D-1)/(2*sz u)
  have su := sz_pos l.2.1
  have p : 0 < 2*sz u := by omega
  have h : 0 ≤ H := Int.ediv_nonneg (by omega) p.le
  have top : D ≤ 2*sz u*(H+1) := by
    unfold H
    linarith [Int.lt_ediv_add_one_mul_self (D-1) p]
  have endp : 2*sz u*H < D := by
    unfold H
    linarith [Int.ediv_mul_le (D-1) p.ne']
  have room := least_grid h su (by exact_mod_cast hq) d small top big
  obtain ⟨i,hi⟩ := max_coord u
  obtain ⟨x,y,ne,o,sm,e,_⟩ := collision hq U h su i (fun _ => ()) (by simpa using room)
  have nz := l.apart o ne hi e
  exact endp.not_ge (((wide _ _ l.1 o nz).trans
    (cross_sz _ _)).trans (mul_le_mul_of_nonneg_left sm p.le))

theorem escape (hq : 0 < q) (h : 0 < H) (d : 0 < D)
    (small : D^3 ≤ (q:ℤ)^2) (enough : 16*(q:ℤ) ≤ H*D)
    (wide : Limited q U D) (hn : n₀ ≠ 0) :
    ∃ v, (q:ℤ) ∣ polar v U ∧ sz v ≤ H ∧ dot n₀ v ≠ 0 := by
  have p : (0:ℤ) < q := by omega
  have big : (q:ℤ) < (H+1)^3 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (q:ℤ))
    linarith [pow_le_pow_left₀ (by positivity) enough 3,
      mul_le_mul_of_nonneg_left small (show 0 ≤ H^3 by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.le
        (show H ≤ H+1 by omega) 3) (sq_nonneg (q:ℤ)),
      show 0 < (q:ℤ)^3 by positivity]
  obtain ⟨u,l⟩ := minimum hq U
  have hi := smallest_upper hq l h.le big
  by_cases z : dot n₀ u = 0
  swap
  · exact ⟨u,l.1,hi,z⟩
  have su := sz_pos l.2.1
  have lo := smallest_lower hq l d small wide
  obtain ⟨i,ei⟩ := max_coord u
  obtain ⟨j,ej⟩ := max_coord n₀
  let F (x : Grid H) := slot _ d (box_cross h.le x u j).1 (box_cross h.le x u j).2
  have room := escape_grid h su p d enough lo hi
  have nz : 0 ≤ slice (4*H*sz u) D := (slice_pos (by positivity) d).le
  obtain ⟨x,y,ne,o,sm,e,f⟩ := collision hq U h.le su i F
    (by simpa only [Fintype.card_fin,Int.toNat_of_nonneg nz] using room)
  let v := point x - point y
  refine ⟨v,o,sm,?_⟩
  intro t
  have m : cross n₀ (cross u v) = 0 := by rw [cross_identity,t,z,zero_smul,zero_smul,sub_self]
  have high := (wide _ _ l.1 o (l.apart o ne ei e)).trans (same_max m hn ej)
  have low := nearby d (box_cross h.le x u j).1 (box_cross h.le x u j).2
    (box_cross h.le y u j).1 (box_cross h.le y u j).2 f
  have eq : cross u v = cross u (point x) - cross u (point y) := by
    ext i
    fin_cases i <;> simp [v,cross] <;> ring
  rw [show cross u (point x) j + 2*H*sz u - (cross u (point y) j + 2*H*sz u) =
    cross u v j by rw [eq, Pi.sub_apply]; ring] at low
  exact low.not_ge high

theorem tangent_frame (hq : 0 < q) (h : 0 < H) (d : 0 < D)
    (small : D^3 ≤ (q:ℤ)^2) (enough : 16*(q:ℤ) ≤ H*D)
    (wide : Limited q U D) :
    frame (fun w => (q:ℤ) ∣ polar w U) H := by
  have pick (n : Vec) := Swell.escape hq h d small enough wide (n₀:=n)
  obtain ⟨u,hu,su,nu⟩ := pick ![0,0,1] (by
    intro e; have t := congrFun e 2; simp at t)
  simp [dot] at nu
  obtain ⟨v,hv,sv,nv⟩ := pick ![0,-u 2,u 1] (by
    intro e;have t := congrFun e 1;simp [nu] at t)
  have ne : cross u v ≠ 0 := by
    intro e
    apply nv
    have t := congrFun e 0
    simp [dot,cross] at t ⊢
    linear_combination t
  obtain ⟨w,hw,sw,nw⟩ := pick _ ne
  exact ⟨u,v,w,hu,hv,hw,su,sv,sw,nw⟩


#print axioms smallest_lower
#print axioms escape
#print axioms tangent_frame
end
end Swell

end ThreeCubesResearch.QC
