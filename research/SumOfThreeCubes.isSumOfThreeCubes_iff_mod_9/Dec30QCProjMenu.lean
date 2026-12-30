import Dec30QCProjFill
import Dec30QCProjClear
import Dec30QCSolidFinite

/-! A finite set of scalar twists, now with the first bounded by six times the absolute level. -/
namespace ThreeCubesResearch.QC

namespace Proj

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox
open Flag.Solid

structure Menu (n M c : ℤ) (q : Eis) : Prop where
  first : 1 ≤ c ∧ c ≤ 6*|n|
  second : Pool n (30*c*M) q
  nz : q.norm ≠ 0
  cop : IsCoprime (30*c*M) q.norm
  good : IsCoprime q.re q.im

theorem menu_finite (n M : ℤ) : {p : ℤ × Eis | Menu n M p.1 p.2}.Finite := by
  let S := Set.Icc 1 (6*|n|)
  let f := fun c : ℤ => {q : Eis | Pool n (30*c*M) q}
  have s : S.Finite := Set.finite_Icc _ _
  have t : (⋃ c ∈ S, f c).Finite := s.biUnion fun c _ => pool_finite _ _
  apply (s.prod t).subset
  rintro ⟨c,q⟩ h
  exact ⟨h.first,Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨h.first,h.second⟩⟩⟩

variable {n M c x y z : ℤ}

theorem choose (hn : ¬∃ i : ℤ, i^3=n) (hM : 0 < M) (hc : 1 ≤ c ∧ c ≤ 6*|n|)
    (he : x^3+y^3+z^3=n) (h : Primitive x y z) (hs : ¬3 ∣ y+z) :
    ∃ q D E, Menu n M c q ∧ Lift n q D E (beta y z) x ∧ beta y z ∣ ev (x:Eis) E := by
  have e : (beta y z).re^3+(beta y z).im^3+x^3=n := by
    change y^3+z^3+x^3=n
    linear_combination he
  have c₀ : 0 < c := by omega
  have hm : 0 < 30*c*M := by positivity
  have hm₁ : 30 ∣ 30*c*M := ⟨c*M,by ring⟩
  have hb := (Cox.away hn he).2
  have hx : beta y z ∣ (n:Eis)-(x:Eis)^3 :=
    ⟨((y+z:ℤ):Eis)*star (beta y z),by linear_combination -Flag.Solid.base he⟩
  obtain ⟨q₀,_,P,_,_,H,hq,_,_,_,_,_,_,_,hp⟩ := short_lift hn e
  obtain ⟨u,v,q,b,co,_,g,ed,sep⟩ := pool_line (k:=1) hn he hs h hm hm₁ hb
    (EisensteinResidual.norm_pos H.nonzero) hq hp H.col
  have pr := Proj.primitive hb hx g ed sep
  have nq : q 0 ≠ 0 := by
    intro r
    rw [r,re_zero,im_zero] at pr
    exact not_isCoprime_zero_zero pr
  have nz : ∀ J : Vec Eis, N (n:Eis) J=q 0*beta y z → J.r ≠ 0 ∨ J.s ≠ 0 ∨ J.t ≠ 0 := by
    intro J eq
    by_contra! bad
    exact (mul_ne_zero nq hb) (by rw [←eq]; simp [N,bad])
  obtain ⟨q',D,L,_⟩ := lift_grid hn hb e (nz _ (g 0)) (ed 0)
  have r : q'=q 0 := mul_right_cancel₀ hb (L.col.symm.trans (g 0))
  subst q'
  exact ⟨q 0,D,_,⟨hc,b,(EisensteinResidual.norm_pos nq).ne',co,pr⟩,L,ed 0⟩

theorem encode (hn : ¬∃ i : ℤ, i^3=n) (hM : 0 < M)
    (he : x^3+y^3+z^3=n) (h : Primitive y x z) (hs : ¬3 ∣ x+z) :
    ∃ c q j, Menu n M c q ∧ Quad n c q j ∧ mark n j=q.norm ∧
      N n j.A=c*(y+z) ∧ Lift n q j.D j.E (beta x z) y := by
  obtain ⟨c,A,B,f⟩ := factor hn he
  obtain ⟨q,D,E,m,g,ed⟩ := choose hn hM f.hc (x:=y) (y:=x) (z:=z)
    (by rw [add_comm (y^3),he]) h hs
  obtain ⟨V,H,w⟩ := fill_both hn he f g ed
  refine ⟨c,q,⟨A,D,V,E,H⟩,m,w,?_,f.norm,g⟩
  change (mul n D (R n E)).s=q.norm
  simp [g.row,sc,thetaSub]

#print axioms menu_finite
#print axioms choose
#print axioms encode

end Proj

end ThreeCubesResearch.QC
