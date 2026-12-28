import Dec28BalanceLift
import Dec28BalanceProgress

/-! Moving the pair by a norm factor after choosing the fixed chart. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n C D j q M : ℤ} {T : Eis} {U : Vec ℤ}

structure Local (n C D M : ℤ) (T : Eis) : Prop where
  pos : 0<T.norm
  sep : IsCoprime T.norm (D*A n C D*M)
  root : ∃ q : ℤ, T.norm∣n-q^3
  phase : ∃ j : ℤ, j^2 ≡ -3 [ZMOD T.norm] ∧ IsCoprime T.norm (j*C)

theorem Local.more (p : Local n C D M T) :
    IsCoprime T.norm (D*(A n C D^2*M)) ∧ IsCoprime T.norm (A n C D^2*D^3) := by
  have ch := p.sep.of_mul_right_left
  have ca := ch.of_mul_right_right
  have cd := ch.of_mul_right_left
  exact ⟨cd.mul_right (ca.pow_right.mul_right p.sep.of_mul_right_right),
    ca.pow_right.mul_right cd.pow_right⟩

theorem Data.path (h : Data n C D U)
    (p : Local n C D M T) (pm : 0<M) (cp : IsCoprime D M) :
    ∃ a b : ℤ, 0<a ∧ ∀ i : ℕ, ∃ Y d : ℤ, ∃ V : Eis,
      Row n C D (a*i+b) Y d T V U ∧ C ≡ D*Y [ZMOD M] ∧
        W n C D ≡ D^3*(T.norm*d) [ZMOD M] ∧ Rel M 1 V := by
  obtain ⟨q,hq⟩ := p.root
  obtain ⟨j,ej,cj⟩ := p.phase
  obtain ⟨z,ez⟩ := root_lift h.square hq ej cj
  obtain ⟨t,ht⟩ := h.root
  let L := A n C D^2*M
  obtain ⟨u,eu,fu⟩ := NormLift.crt (h.coprime_A.pow_right.mul_right cp :
    IsCoprime D L) t 0
  obtain ⟨b,g,eb⟩ := NormLift.crt p.more.1 z u
  let a := T.norm*(D*L)
  refine ⟨a,b,mul_pos p.pos (mul_pos h.dpos (mul_pos (sq_pos_of_ne_zero h.anonzero) pm)),?_⟩
  intro i
  let r := a*i+b
  have e : b ≡ r [ZMOD a] := Int.modEq_iff_dvd.mpr ⟨i,by unfold r;ring⟩
  have dv := ez r (g.trans (e.of_dvd (dvd_mul_right ..)))
  have de : u ≡ r [ZMOD D*L] := eb.trans (e.of_dvd (dvd_mul_left ..))
  have dvr := (fu.trans (de.of_dvd (dvd_mul_left ..))).dvd_iff.mp (dvd_zero _)
  have de' : t ≡ r [ZMOD D] := eu.trans (de.of_dvd (dvd_mul_right ..))
  have dr := (((de'.pow 2).mul_left 3).add_left C).dvd_iff.mp ht
  obtain ⟨Y,d,V,f,ey,ed,ev⟩ :=
    h.specialize (T:=1) (w:=W n C D) (M:=M) (r:=r)
      (by simp) (by simpa using dvr) dr
  rw [f.factor,map_one,mul_one,←mul_assoc] at dv
  obtain ⟨k,hk⟩ := p.more.2.dvd_of_dvd_mul_left dv
  rw [hk] at ed
  exact ⟨Y,k,V,f.transfer k hk,ey,ed,ev⟩

#print axioms Data.path

end ThreeCubesResearch.CubicBalance
