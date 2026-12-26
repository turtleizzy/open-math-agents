import Dec26GridFixed
import Dec26RationalReciprocity

/-! A necessary restriction on twists at the ramified prime. -/

namespace ThreeCubesResearch.NormGrid
open EisensteinResidual QuadraticAlgebra TripleReciprocity

private theorem imag_cube (a : Eis) : 3 ∣ (a^3).im := by
  refine ⟨a.re*a.im*(a.re-a.im),?_⟩
  simp only [pow_succ,pow_zero,one_mul,im_mul,re_mul]
  ring

private theorem imag_norm {n : ℤ} (hn : 3 ∣ n) (B : Vec Eis) : 3 ∣ (N (n:Eis) B).im := by
  have h : (3:Eis) ∣ N (n:Eis) B-B.r^3 := by
    refine ⟨((n/3:ℤ):Eis)*(B.s^3+(n:Eis)*B.t^3-3*B.r*B.s*B.t),?_⟩
    have hn3 : (n:Eis) = 3*((n/3:ℤ):Eis) := by exact_mod_cast (Int.mul_ediv_cancel' hn).symm
    unfold N
    linear_combination (B.s^3+(n:Eis)*B.t^3-3*B.r*B.s*B.t)*hn3
  obtain ⟨w,hw⟩ := h
  have k : (N (n:Eis) B).im-(B.r^3).im = 3*w.im := by
    rw [show (3:Eis)=((3:ℤ):Eis) by norm_num] at hw
    simpa only [im_sub,im_mul,re_intCast,im_intCast,Int.cast_id,zero_mul,add_zero,mul_zero]
      using congrArg im hw
  exact (dvd_sub_left (imag_cube _)).mp ⟨w.im,k⟩

theorem hard_twist {n z d : ℤ} {C q : Eis} {B : Vec Eis}
    (hn : Hard n) (hd : ¬3 ∣ d) (he : C.re^3+C.im^3+z^3=n*d^3)
    (hq : N (n:Eis) B = q*C) : 3 ∣ q.re := by
  obtain ⟨diff,sum,_⟩ := hard_residues (TripleReciprocity.scale hn hd) he
  have h3 : (3:ℤ) ∣ n := by unfold Hard at hn; omega
  have h := imag_norm h3 B
  rw [hq,im_mul,show q.re*C.im + q.im*C.re + -1*q.im*C.im =
      q.re*C.im+q.im*(C.re-C.im) by ring] at h
  have dv := (dvd_add_left (dvd_mul_of_dvd_right diff q.im)).mp h
  exact (Int.prime_three.dvd_mul.mp dv).resolve_right (by omega)

theorem restrict_twist {n : ℤ} {q : Eis} {A : Vec ℤ} {B : Vec Eis}
    (hn : Hard n) (h : Grid n q A B) : 3 ∣ q.re := by
  obtain ⟨C,z,hc⟩ := (grid_iff n q A B).mp h
  exact hard_twist (d:=1) (z:=z) hn (by decide) (by simpa using hc.sound) hc.col

theorem hard_fixed_twist {n : ℤ} (hn : Hard n) (nc : ¬∃ a : ℤ, a^3=n) :
    ∃ q : Eis, q ≠ 0 ∧ q.norm ≤ twistBound n ∧ 3 ∣ q.re ∧
      ∀ M L : ℕ, 0 < M → GoodScale n q M L := by
  have ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
    unfold Hard at hn
    change ¬(n%9=4 ∨ n%9=5)
    omega
  obtain ⟨q,hq,hb,h⟩ := fixed_twist ha nc
  obtain ⟨d,_,_,hr,_,A,B,C,z,_,eqn,_,he,_⟩ := h 3 0 (by decide)
  have hd : ¬(3:ℤ) ∣ (d:ℤ) := by
    change d%3=1%3 at hr
    omega
  exact ⟨q,hq,hb,hard_twist hn hd he eqn,h⟩

#print axioms restrict_twist
#print axioms hard_fixed_twist
end ThreeCubesResearch.NormGrid
