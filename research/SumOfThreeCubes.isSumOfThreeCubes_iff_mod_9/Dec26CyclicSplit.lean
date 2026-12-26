import Dec26CyclicLeading

/-! A split product with zero sum gives a smaller rational pair,
without introducing a pole at the designated parameter. -/
namespace ThreeCubesResearch.CyclicField
open Polynomial

def Small (f : ℚ[X]) (t : ℚ) (m : ℕ) : Prop :=
  ∃ a b d : ℚ[X], IsCoprime a b ∧ d.eval t ≠ 0 ∧ a^3+b^3=f*d^3 ∧
    max a.natDegree b.natDegree ≤ m

private theorem rescale {x p : ℚ[X]} {c u : ℚ}
    (eq : x=C x.leadingCoeff*p^3) (lc : x.leadingCoeff=c*u^3) :
    x=C (-c)*(C (-u)*p)^3 := by
  rw [eq,lc,map_mul,map_pow,map_neg,map_neg]
  ring

theorem split_last {x y z f d g : ℚ[X]} {q t : ℚ} {m : ℕ}
    (nf : f ≠ 0) (lf : f.leadingCoeff=q^3) (hd : d.eval t ≠ 0)
    (xy : IsCoprime x y) (xz : IsCoprime x z) (yz : IsCoprime y z)
    (sum : x+y+z=0) (prod : x*y*z*g^3=f*d^3) (fz : f ∣ z)
    (xm : x.natDegree ≤ m) (ym : y.natDegree ≤ m) : Small f t m := by
  obtain ⟨w,hw⟩ := fz
  have pw : x*y*w*g^3=d^3 := by
    apply mul_left_cancel₀ nf
    rw [hw] at prod
    linear_combination prod
  have dg : g ∣ d := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp
    ⟨x*y*w,by rw [←pw]; ring⟩
  obtain ⟨r,dr⟩ := dg
  have hd0 : d≠0 := by intro h; simp [h] at hd
  have gr := mul_ne_zero_iff.mp (dr.symm.trans_ne hd0)
  have pr : x*y*w=r^3 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 gr.1)
    rw [pw,dr,mul_pow,mul_comm]
  have nn : x*y*w≠0 := pr.trans_ne (pow_ne_zero _ gr.2)
  simp only [ne_eq,mul_eq_zero,not_or] at nn
  have wdz : w∣z := ⟨f,by rw [hw]; ring⟩
  have xw := xz.of_isCoprime_of_dvd_right wdz
  have yw := yz.of_isCoprime_of_dvd_right wdz
  obtain ⟨p,_,ep⟩ := cube_extract (xy.mul_right xw) nn.1.1
    (show x*(y*w)=r^3 by rw [←mul_assoc,pr])
  obtain ⟨s,_,es⟩ := cube_extract (xy.symm.mul_right yw) nn.1.2
    (show y*(x*w)=r^3 by rw [←mul_assoc,mul_comm y,pr])
  obtain ⟨v,_,ev⟩ := cube_extract (xw.symm.mul_right yw.symm) nn.2
    (show w*(x*y)=r^3 by rw [mul_comm,pr])
  have plc := congrArg Polynomial.leadingCoeff pr
  simp only [leadingCoeff_mul,leadingCoeff_pow] at plc
  have nl := leadingCoeff_ne_zero.mpr gr.2
  have nq : q≠0 := by
    intro h
    apply leadingCoeff_ne_zero.mpr nf
    rw [lf,h]; norm_num
  have opp := leading_triple (mul_ne_zero nq nl)
    sum (by rw [hw,leadingCoeff_mul,lf,mul_pow,←plc]; ring)
  rw [hw,leadingCoeff_mul,lf] at opp
  obtain ⟨a,b,ua,ub⟩ := scale_triple plc nl nq opp
  have ea := rescale ep ua
  have eb := rescale es ub
  have da : C (-a)*p ∣ x := ⟨C (-w.leadingCoeff)*(C (-a)*p)^2,by rw [ea]; ring⟩
  have db : C (-b)*s ∣ y := ⟨C (-w.leadingCoeff)*(C (-b)*s)^2,by rw [eb]; ring⟩
  refine ⟨C (-a)*p,C (-b)*s,v,(xy.of_isCoprime_of_dvd_left da).of_isCoprime_of_dvd_right db,
    ?_,?_,max_le ((natDegree_le_of_dvd da nn.1.1).trans xm) ((natDegree_le_of_dvd db nn.1.2).trans ym)⟩
  · intro hv
    have hh := congrArg (eval t) pw
    rw [ev] at hh
    simp [hv] at hh
    exact pow_ne_zero 3 hd hh.symm
  · apply mul_left_cancel₀ (show C w.leadingCoeff ≠ 0 from C_ne_zero.mpr (leadingCoeff_ne_zero.mpr nn.2))
    rw [ea,eb] at sum
    rw [show z=f*(C w.leadingCoeff*v^3) from hw.trans (congrArg (f*·) ev)] at sum
    simp only [map_neg] at sum ⊢
    linear_combination -sum

theorem split_three {x y z f d g : ℚ[X]} {q t : ℚ} {m : ℕ}
    (pf : Prime f) (lf : f.leadingCoeff=q^3) (hd : d.eval t ≠ 0)
    (xy : IsCoprime x y) (sum : x+y+z=0) (prod : x*y*z*g^3=f*d^3) (fd : f ∣ x*y*z)
    (xm : x.natDegree ≤ m) (ym : y.natDegree ≤ m) (zm : z.natDegree ≤ m) : Small f t m := by
  obtain ⟨a,b,h⟩ := xy
  have xz : IsCoprime x z := ⟨a-b,-b,by linear_combination h-b*sum⟩
  have yz : IsCoprime y z := ⟨b-a,-a,by linear_combination h-a*sum⟩
  have c : IsCoprime x y := ⟨a,b,h⟩
  rcases pf.dvd_mul.mp fd with hxy|hz
  · rcases pf.dvd_mul.mp hxy with hx|hy
    · exact split_last pf.ne_zero lf hd yz c.symm xz.symm (by linear_combination sum)
        (g:=g) (by linear_combination prod) hx ym zm
    · exact split_last pf.ne_zero lf hd xz c yz.symm (by linear_combination sum)
        (g:=g) (by linear_combination prod) hy xm zm
  · exact split_last pf.ne_zero lf hd c xz yz sum prod hz xm ym

end ThreeCubesResearch.CyclicField
