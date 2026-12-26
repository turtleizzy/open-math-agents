import Dec26LiftStrong
import Dec26GridLift

/-! Recover an exact quadratic norm and a cube, keeping a prescribed
denominator in the Eisenstein ring. -/
namespace ThreeCubesResearch.NormLift
open EisensteinResidual QuadraticAlgebra NormGrid

theorem scalar_congr {a b : Eis} {m : ℤ} (ha : a.re ≡ b.re [ZMOD m])
    (hb : a.im ≡ b.im [ZMOD m]) : (m:Eis) ∣ b-a := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp ha
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hb
  refine ⟨pair u v,?_⟩
  apply QuadraticAlgebra.ext
  · simpa [pair] using hu
  · simpa [pair] using hv

theorem norm_congr {a b c d e f : Eis} {m n : ℤ}
    (ha : (m:Eis) ∣ a-d) (hb : (m:Eis) ∣ b-e) (hc : (m:Eis) ∣ c-f) :
    (m:Eis) ∣ N (n:Eis) ⟨a,b,c⟩-N (n:Eis) ⟨d,e,f⟩ := by
  let I : Ideal Eis := Ideal.span {(m:Eis)}
  have hom (x y : Eis) : (m:Eis) ∣ x-y ↔ Ideal.Quotient.mk I x=Ideal.Quotient.mk I y :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq.symm
  apply (hom _ _).mpr
  simp only [N,map_add,map_sub,map_mul,map_pow,(hom _ _).mp ha,(hom _ _).mp hb,
    (hom _ _).mp hc]

theorem coefficient_form (n : ℤ) (B : Vec Eis) :
    (R n B).s=row n B.r.re B.r.im B.s.re B.s.im B.t.re B.t.im ∧
    (R n B).t=tail B.r.re B.r.im B.s.re B.s.im B.t.re B.t.im := by
  constructor <;> simp only [R,polar,norm_formula,row,tail,form,bil] <;> ring

theorem lift_norm {n m : ℤ} (hn : n≠0) (hm : m≠0) (B : Vec Eis)
    (h : (R n B).s ≡ 1 [ZMOD (24*n*m)^2])
    (h' : (R n B).t ≡ 0 [ZMOD (24*n*m)^2]) :
    ∃ (B' : Vec Eis) (z : ℤ), R n B'=thetaSub z ∧
      (m:Eis) ∣ B'.r-B.r ∧ (m:Eis) ∣ B'.s-B.s ∧ (m:Eis) ∣ B'.t-B.t ∧
      (m:Eis) ∣ N (n:Eis) B'-N (n:Eis) B := by
  rw [(coefficient_form n B).1] at h
  rw [(coefficient_form n B).2] at h'
  obtain ⟨u,v,a,b,c,d,_,h1,h2,hu,hv,ha,hb,hc,hd⟩ := lift hn hm h h'
  let B' : Vec Eis := ⟨pair u v,pair a b,pair c d⟩
  have hr := scalar_congr (b:=B'.r) (a:=B.r) hu hv
  have hs := scalar_congr (b:=B'.s) (a:=B.s) ha hb
  have ht := scalar_congr (b:=B'.t) (a:=B.t) hc hd
  refine ⟨B',-(R n B').r,?_,hr,hs,ht,norm_congr hr hs ht⟩
  apply Vec.ext
  · simp [thetaSub]
  · exact (coefficient_form n B').1.trans h1
  · exact (coefficient_form n B').2.trans h2

#print axioms lift_norm

end ThreeCubesResearch.NormLift
