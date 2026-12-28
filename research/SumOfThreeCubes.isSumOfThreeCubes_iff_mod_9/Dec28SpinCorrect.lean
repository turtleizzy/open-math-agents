import Dec28SpinArea

/-! Solving both quadratic equations by correcting L while preserving the cubic congruence. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra
open ResidualTransfer (Rel)

variable {m n n' d k : ℤ} {L h u v L' h' u' v' : Eis}

private def correction (h v : Eis) (x y : ℤ) : Eis :=
  ⟨(2*v.im-v.re)*x+(h.re-2*h.im)*y,(v.im-2*v.re)*x+(2*h.re-h.im)*y⟩

theorem correct (ha : cross h v=k) (s : Near n (3*k*m) k L h u v) :
    ∃ X : Eis, Rel m X L ∧ lowForm n X h u v=0 ∧ highForm n X h u v= -2 := by
  obtain ⟨x,hx⟩ := s.low.dvd
  obtain ⟨y,hy⟩ := s.high.dvd
  let c := correction h v x y
  refine ⟨L-(m:Eis)*c,?_,?_,?_⟩
  · constructor
    · refine Int.modEq_iff_dvd.mpr ⟨c.re,?_⟩
      simp
    · refine Int.modEq_iff_dvd.mpr ⟨c.im,?_⟩
      simp
  · rw [←ha] at hx
    simp [lowForm,c,correction,cross,polar] at hx ⊢
    linear_combination -hx
  · rw [←ha] at hy
    simp [highForm,c,correction,cross,polar] at hy ⊢
    linear_combination -hy

def Marked (n m k : ℤ) (L h u v : Eis) : Prop :=
  lowForm n L h u v=0 ∧ highForm n L h u v= -2 ∧ Rel m (detForm n L h u v) 1 ∧
    cross h v=k ∧ IsCoprime h.re h.im

theorem strengthen (s : Near n (3*k*m) k L h u v) (hc : IsCoprime (3*k*m) h.norm) :
    ∃ H V : Eis, Rel (3*k*m) H h ∧ Rel (3*k*m) V v ∧
    ∀ U : Eis, Rel (3*k*m) U u → ∃ X : Eis, Rel m X L ∧ Marked n m k X H U V := by
  obtain ⟨H,V,eh,ev,prim,ha⟩ := fix_area hc s.area
  refine ⟨H,V,eh,ev,?_⟩
  intro U eu
  have a := s.move (Rel.refl _) eh eu ev
  obtain ⟨X,hx,h0,h1⟩ := correct ha a
  have b := (a.reduce (dvd_mul_left m (3*k))).move hx (Rel.refl _) (Rel.refl _) (Rel.refl _)
  exact ⟨X,hx,h0,h1,b.det,ha,prim⟩

theorem Marked.exact {L h u v : Eis} (s : Marked n m k L h u v)
    (e : detForm n L h u v=1) : System n 1 L h u v := by
  refine ⟨by simp,s.1,?_,?_⟩
  · simpa using s.2.1
  · simpa using e

end ThreeCubesResearch.Spin
