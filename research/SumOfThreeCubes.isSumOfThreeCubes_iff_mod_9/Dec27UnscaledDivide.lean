import Dec27UnscaledOrder
import Dec27TriMove
import Dec26AdjFactor

/-! Two integral division rules, one from proximity and one from evaluation. -/
namespace ThreeCubesResearch.Unscaled
open NormGrid ThreeFactors
variable {n m z : ℤ} {A D : Vec ℤ}

theorem div_eval (nz : N n A ≠ 0) (hz : N n A ∣ n-z^3)
    (ha : N n A ∣ ev z A) (hd : N n A ∣ ev z D) :
    ∃ C, mul n A C=D := by
  obtain ⟨T,hT⟩ := divides_adjoint hz ha
  obtain ⟨j,hj⟩ := hd
  let V : Vec ℤ := ⟨D.s+z*D.t,D.t,0⟩
  let Q := adj n A
  have h : mul n D Q = blend (ev z D) 1 Q (mul n (mul n (thetaSub z) Q) V) := by
    apply Vec.ext <;> simp only [blend,mul,V,ev,thetaSub] <;> ring
  change mul n (thetaSub z) Q=sc (N n A) T at hT
  refine ⟨blend j 1 Q (mul n T V),?_⟩
  have k : mul n D (adj n A)=sc (N n A) (blend j 1 Q (mul n T V)) := by
    change mul n D Q=_
    rw [h,hT,hj,mul_sc]
    apply Vec.ext <;> simp only [blend,sc] <;> ring
  apply sc_inj nz
  rw [NormGrid.mul_comm n A,←mul_sc,←k,adj_cancel]

theorem near (e : congruent m A D) :
    ∃ W, A=blend 1 m D W := by
  obtain ⟨a,ha⟩ := e.1.symm.dvd
  obtain ⟨b,hb⟩ := e.2.1.symm.dvd
  obtain ⟨c,hc⟩ := e.2.2.symm.dvd
  exact ⟨⟨a,b,c⟩,Vec.ext (by simp [blend];omega) (by simp [blend];omega)
    (by simp [blend];omega)⟩

theorem quotient (h : congruent (N n D*m) A D) :
    ∃ Q : Vec ℤ, mul n Q D=A ∧ N n Q ≡ 1 [ZMOD m] := by
  obtain ⟨W,hw⟩ := near h
  let Z := mul n W (adj n D)
  let O : Vec ℤ := ⟨1,0,0⟩
  refine ⟨blend 1 m O Z,?_,?_⟩
  · have h' : mul n (blend 1 m O Z) D=blend 1 m D (mul n Z D) := by
      apply Vec.ext <;> simp only [mul,blend,O] <;> ring
    have v : mul n Z D=sc (N n D) W := adj_cancel _ _ _
    rw [h',v,hw]
    apply Vec.ext <;> simp only [blend,sc] <;> ring
  have g (x : ℤ) : m*x ≡ 0 [ZMOD m] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have r := (g Z.r).add_left (1:ℤ)
  have s := g Z.s
  have t := g Z.t
  simpa [N,blend,O,mul_assoc] using
    (((r.pow 3).add ((s.pow 3).mul_left n)).add ((t.pow 3).mul_left (n^2))).sub
      (((r.mul s).mul t).mul_left (3*n))

theorem replace_left {V W : Vec ℤ} (h : congruent m A D)
    (e : mul n D V=sc m W) : ∃ C, mul n A V=sc m C := by
  obtain ⟨T,ht⟩ := near h
  have j : mul n A V=blend 1 m (mul n D V) (mul n T V) := by
    rw [ht]
    apply Vec.ext <;> simp only [blend,mul] <;> ring
  refine ⟨blend 1 1 W (mul n T V),?_⟩
  rw [j,e]
  apply Vec.ext <;> simp only [blend,sc] <;> ring

#print axioms div_eval
#print axioms quotient
end ThreeCubesResearch.Unscaled
