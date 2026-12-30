import Dec30QCCoxAvoid
import Dec30QCCoxDecode
import Mathlib.Data.Int.Interval

/-! The finite twist set may additionally avoid any prescribed positive integer in the second norm. -/
namespace ThreeCubesResearch.QC

namespace Cox

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary

structure Menu (n M a : ℤ) (q : Eis) : Prop where
  ha : 0 < a
  ha' : a ≤ twistBound n
  hq : 0 < q.norm
  hq' : q.norm ≤ bound n (6*a*M)
  cop : IsCoprime (6*a*M) q.norm

private theorem finite_q (k : ℤ) : {q : Eis | 0 < q.norm ∧ q.norm ≤ k}.Finite := by
  have f := Set.finite_Icc (-(2*k)) (2*k)
  apply Set.Finite.of_injOn (f:=fun q : Eis => (q.re,q.im)) _ _ (f.prod f)
  · rintro q ⟨h,h'⟩
    rw [norm_formula] at h h'
    have a : 3*q.re^2 ≤ 4*k := by nlinarith [sq_nonneg (q.re-2*q.im)]
    have b : 3*q.im^2 ≤ 4*k := by nlinarith [sq_nonneg (q.im-2*q.re)]
    exact ⟨⟨by nlinarith,by nlinarith⟩,⟨by nlinarith,by nlinarith⟩⟩
  · intro a _ b _ e
    exact QuadraticAlgebra.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem menu_finite (n M : ℤ) : {p : ℤ × Eis | Menu n M p.1 p.2}.Finite := by
  let S := Set.Ioc 0 (twistBound n)
  let f := fun a : ℤ => {q : Eis | 0 < q.norm ∧ q.norm ≤ bound n (6*a*M)}
  have s : S.Finite := Set.finite_Ioc _ _
  have t : (⋃ a ∈ S, f a).Finite := s.biUnion fun a _ => finite_q _
  apply (s.prod t).subset
  rintro ⟨a,q⟩ h
  have ha : a ∈ S := ⟨h.ha,h.ha'⟩
  exact ⟨ha,Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,h.hq,h.hq'⟩⟩⟩

theorem encode {n M x y z : ℤ} (hM : 0 < M) (hn : ¬∃ i : ℤ, i^3=n)
    (he : x^3+y^3+z^3=n) (h : Flag.Solid.Primitive y x z) (hs : ¬3 ∣ x+z) :
    ∃ a q j, Menu n M a q ∧ Quad n a q j ∧ Decoded n a q j x y z 1 := by
  have e : (beta y z).re^3+(beta y z).im^3+x^3=n := by
    change y^3+z^3+x^3=n
    linear_combination he
  obtain ⟨p,A,B,_,_,H,hp,_⟩ := short_lift hn e
  have ha := EisensteinResidual.norm_pos H.nonzero
  have hm : 0 < 6*p.norm*M := by positivity
  obtain ⟨q,D,E,hq,cop,G,ed⟩ := avoid hn (x:=y) (y:=x) (z:=z)
    (by rw [add_comm (y^3),he]) h hs hm ⟨2*p.norm*M,by ring⟩
  obtain ⟨V,hv,gv⟩ := real_fill hn H G
  obtain ⟨T,ht,gt⟩ := eis_fill hn H G ed
  exact ⟨p.norm,q,⟨A,D,V,B,E,T⟩,
    ⟨ha,hp,EisensteinResidual.norm_pos G.nonzero,hq,cop⟩,
    ⟨hv,gv,ht,gt⟩,⟨H.row,G.row,H.balance,G.balance,G.col⟩⟩

#print axioms menu_finite
#print axioms encode

end Cox

end ThreeCubesResearch.QC
