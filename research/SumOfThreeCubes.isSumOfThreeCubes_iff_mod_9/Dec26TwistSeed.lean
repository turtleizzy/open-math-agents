import Dec26TwistUnit
import Dec26RationalReciprocity
import Dec26LiftNorm

/-! Primitive Eisenstein multipliers in prescribed classes. No prime
existence theorem or estimate on rational point denominators is needed. -/
namespace ThreeCubesResearch.TwistSeed
open CubicPath TripleReciprocity NormLift

theorem homogeneous_seed {n m : ℤ} (hn : Hard n) (hm : IsCoprime 3 m) :
    ∃ x y z d : ℤ, x^3+y^3+z^3=n*d^3 ∧ IsCoprime 3 d ∧ IsCoprime d z ∧
      IsCoprime m x ∧ m∣y ∧ m∣d ∧ m∣z+x := by
  have h4 : n%9≠4 := by unfold Hard at hn; omega
  have h5 : n%9≠5 := by unfold Hard at hn; omega
  have h9 : n%9≠0 := by unfold Hard at hn; omega
  obtain ⟨j,s,_,hs⟩ := FiniteDenominators.seed_path n
    (fun h => h.elim (fun h => h4 (show n%9=4 from h)) (fun h => h5 (show n%9=5 from h))) h9
  obtain ⟨Q,eq,c3,cd,cx,dy,dd,ds⟩ := flex hs hm (first_bound j n s)
  refine ⟨Q 1,Q 2,Q 0,Q 3,?_,c3,cd.symm,cx,dy,dd,ds⟩
  unfold On at eq
  linear_combination eq

private theorem root_mod {n z d m : ℤ} (h : m ∣ n*d^3-z^3) (hc : IsCoprime d z) :
    ∃ w : ℤ, m ∣ n-w^3 := by
  have cp : IsCoprime d (n*d^3-z^3) := by
    rw [show n*d^3-z^3= -(z^3)+(n*d^2)*d by ring]
    exact (hc.pow_right.neg_right).add_mul_right_right _
  have cm := cp.of_isCoprime_of_dvd_right h
  have cm3 := cm.symm.pow_right (n:=3)
  obtain ⟨u,v,hv⟩ := cm
  have hx : m ∣ d*(u*z)-z := ⟨-v*z,by linear_combination z*hv⟩
  refine ⟨u*z,cm3.dvd_of_dvd_mul_left ?_⟩
  have hz : m ∣ (d*(u*z))^3-z^3 := ((Int.modEq_iff_dvd.mpr hx).pow 3).dvd
  convert dvd_sub h hz using 1
  ring

theorem good_seed {n m : ℤ} (hn : Hard n ∨ n%9=8) (hm : IsCoprime 3 m) :
    ∃ x y z d : ℤ, x^3+y^3+z^3=n*d^3 ∧ IsCoprime 3 d ∧ IsCoprime d z ∧
      IsCoprime m x ∧ m∣y ∧ m∣d ∧ m∣z+x ∧ ¬3∣x ∧ 3∣x-y := by
  rcases hn with h|h
  · obtain ⟨x,y,z,d,eq,c3,cd,cx,dy,dd,ds⟩ := homogeneous_seed h hm
    obtain ⟨hd,hs,_,_⟩ := hard_residues (TripleReciprocity.scale h
      (Int.prime_three.coprime_iff_not_dvd.mp c3)) eq
    exact ⟨x,y,z,d,eq,c3,cd,cx,dy,dd,ds,by omega,hd⟩
  · exact unit_seed h hm

theorem primitive {n m : ℤ} (hn : Hard n ∨ n%9=8) (hm : IsCoprime 3 m) :
    ∃ a b w : ℤ, IsCoprime a b ∧ m ∣ b ∧ 3 ∣ a-b ∧ IsCoprime (3*m) (form a b) ∧
      form a b ∣ n-w^3 := by
  obtain ⟨x,y,z,d,eq,c3,cd,cx,dy,_,_,hx3,hd⟩ := good_seed hn hm
  have pr := Int.prime_three
  have hs : ¬3 ∣ x+y := by omega
  have hu := TripleReciprocity.norm_three hs
  rw [norm_factor] at hu
  have hx : x≠0 := fun e => hx3 (e ▸ dvd_zero _)
  obtain ⟨g,a,b,ex,ey,cab⟩ := remove_gcd hx y
  have hg : ¬(3:ℤ) ∣ g := fun h => hs (by rw [ex,ey,←mul_add]; exact dvd_mul_of_dvd_left h _)
  have cg := cx.of_isCoprime_of_dvd_right (show g ∣ x from ⟨a,ex⟩)
  have mb := cg.dvd_of_dvd_mul_left (show m ∣ g*b by rwa [←ey])
  have h3 : 3∣a-b := (pr.coprime_iff_not_dvd.mpr hg).dvd_of_dvd_mul_left
    (by rwa [mul_sub,←ex,←ey])
  have hf : form a b ∣ form x y := ⟨g^2,by rw [ex,ey]; unfold form; ring⟩
  have c3f := pr.coprime_iff_not_dvd.mpr (show ¬3 ∣ form x y from hu)
  have cf : IsCoprime m (form x y) := by
    obtain ⟨r,hr⟩ := dy
    rw [show form x y=x^2+((y-x)*r)*m by rw [hr]; unfold form; ring]
    exact cx.pow_right.add_mul_right_right _
  have hx3 : form x y ∣ n*d^3-z^3 := ⟨x+y,by unfold form; linear_combination -eq⟩
  obtain ⟨w,hw⟩ := root_mod hx3 cd
  exact ⟨a,b,w,cab,mb,h3,(c3f.mul_left cf).of_isCoprime_of_dvd_right hf,hf.trans hw⟩

#print axioms homogeneous_seed
#print axioms primitive
end ThreeCubesResearch.TwistSeed
