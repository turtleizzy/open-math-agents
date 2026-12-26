import Dec26TriProject
import Dec26TwistSeed

/-! Select the Eisenstein multiplier before fixing the 3-adic precision.
The four rows cover all admissible residues after a possible global sign. -/
namespace ThreeCubesResearch.TriLift
open NormGrid EisensteinResidual QuadraticAlgebra NormLift

def Allowed (n : ℤ) := (n%9=0 ∨ n%9=2) ∨ (n%9=6 ∨ n%9=8)

structure Factor (n : ℤ) (C : Eis) : Prop where
  prim : IsCoprime C (star C)
  cop : IsCoprime (24*n) C.norm
  unit : IsCoprime 3 C.norm
  root : ∃ w : ℤ, C.norm ∣ n-w^3

theorem mod_three {C : Eis} (h : IsCoprime 3 C.norm) : (C.norm:ZMod 3) = 1 := by
  have ne : (C.norm:ZMod 3) ≠ 0 := fun e => Int.prime_three.coprime_iff_not_dvd.mp h
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp e)
  rw [norm_formula] at ne ⊢
  push_cast at ne ⊢
  exact (show ∀ x y : ZMod 3, x^2-x*y+y^2 ≠ 0 → x^2-x*y+y^2=1 by decide) _ _ ne

theorem source {n d : ℤ} (hn : n%9=6 ∨ n%9=8) (hd : IsCoprime 3 d) :
    ∃ a b : ℤ, Factor n (pair a b) ∧ 3∣a-b ∧ d∣b := by
  have nz : 24*n ≠ 0 := by omega
  obtain ⟨k,r,hr,eq⟩ := CubicPath.split_three nz
  have hh : TripleReciprocity.Hard n ∨ n%9=8 :=
    hn.elim (fun h => Or.inl (Or.inr h)) Or.inr
  obtain ⟨a,b,w,cab,mb,h3,co,hw⟩ := TwistSeed.primitive hh
    ((Int.prime_three.coprime_iff_not_dvd.mpr hr).mul_right hd)
  have he : form a b = (pair a b).norm := (norm_formula (pair a b)).symm
  rw [he] at co hw
  have c3 := co.of_mul_left_left
  refine ⟨a,b,⟨EisensteinCube.conjugates_coprime cab ?_,?_,c3,⟨w,hw⟩⟩,h3,
    (dvd_mul_left d r).trans mb⟩
  · rw [norm_formula] at c3
    exact c3
  · rw [eq]
    exact c3.pow_left.mul_left co.of_mul_left_right.of_mul_left_left

theorem rotated {n a b : ℤ} (hn : n%9=6 ∨ n%9=8) (h : Factor n (pair a b))
    (hd : 3 ∣ a-b) : Base n (ell (star (pair a b)*star (pair a b))) (1*(pair a b).norm) := by
  have he : ell (star (pair a b)*star (pair a b))=(pair a b).norm-3*(a*b) := by
    simp [ell,pair,norm_formula]
    ring
  rw [he,one_mul]
  refine ⟨?_,Or.inr ⟨hn,?_⟩⟩
  · push_cast
    rw [mod_three h.unit,show (3:ZMod 3)=0 by decide,zero_mul,sub_zero]
  · obtain ⟨k,hk⟩ := hd
    refine ⟨3*k^2-a*b,?_⟩
    rw [norm_formula]
    dsimp [pair]
    linear_combination 3*(a-b+3*k)*hk

theorem one {n : ℤ} (hn : n≠0) (ha : Allowed n) (k : ℕ) :
    Output n 1 (3^k) := by
  rcases ha with h|h
  · refine project (C:=1) (T:=1) hn isCoprime_one_left (by rw [map_one]; exact isCoprime_one_right)
      (by rw [map_one]; exact isCoprime_one_right)
      ⟨0,by simp⟩ (by simp) ?_ k
    exact ⟨by decide,Or.inl ⟨h,by decide⟩⟩
  · obtain ⟨a,b,hf,hd,_⟩ := source h (isCoprime_one_right : IsCoprime (3:ℤ) 1)
    exact project hn hf.prim hf.cop hf.unit hf.root (by simp) (rotated h hf hd) k

#print axioms one
end ThreeCubesResearch.TriLift
