import Dec28EBRamOrder
import Dec28EBTanAll

/-! Stabilization of integral lifts when the level has exact 3-adic valuation one. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra CubicPath

variable {n m : ℤ} {P : Point ℤ} {A : Vec ℤ} {B : Vec Eis}

def AtScale (n m : ℤ) (P : Point ℤ) := ∃ A B, Project n A B (scale m P)

theorem scale_mul (a b : ℤ) (P : Point ℤ) :
    scale a (scale b P)=scale (a*b) P := by
  funext i
  simp only [scale,mul_assoc]

theorem project_by3 : Project n (sc 3 A) (sc 3 B) (scale 27 P) ↔ Project n A B P := by
  have c : (3:Eis)=put (3:ℤ) := by
    rw [show (3:Eis)=((3:ℤ):Eis) by simp]
    apply QuadraticAlgebra.ext <;> simp [put]
  have r : mul n (sc 3 A) (factor n (sc 3 B))=sc 27 (mul n A (factor n B)) := by
    rw [c,factor_sc,mul_scaled]
    norm_num
  have t : N (n:Eis) (sc 3 B)=27*N (n:Eis) B := by rw [norm_sc];norm_num
  have e : N n (sc 3 A)=27*N n A := by rw [norm_sc];norm_num
  have f : C (scale 27 P)=27*C P := by rw [C_scale];norm_num
  constructor
  · intro h
    refine ⟨sc_inj (by decide : (27:ℤ)≠0) ?_,
      mul_left_cancel₀ (by norm_num : (27:Eis)≠0) ?_,
      mul_left_cancel₀ (by decide : (27:ℤ)≠0) ?_⟩
    · rw [←r,h.row,H_scale]
    · rw [←t,h.col,f]
    rw [←e,h.balance,S_scale]
  intro h
  constructor
  · rw [r,h.row,H_scale]
  · rw [t,h.col,f]
  rw [e,h.balance,S_scale]

theorem AtScale.up (h : AtScale n m P) : AtScale n (27*m) P := by
  obtain ⟨A,B,h⟩ := h
  exact ⟨sc 3 A,sc 3 B,by rw [←scale_mul];exact project_by3.mpr h⟩

theorem AtScale.down (j : Ramified n) (u : 3∣m) (h : AtScale n (27*m) P) : AtScale n m P := by
  obtain ⟨A,B,h⟩ := h
  have d : 81∣27*m := by omega
  obtain ⟨U,rfl⟩ := cancel_int j (A:=A) (by
    rw [h.balance,S_scale]
    exact dvd_mul_of_dvd_left d _)
  have dz : (81:Eis)∣((27*m:ℤ):Eis) := by
    simpa only [Int.coe_castRingHom,Int.cast_ofNat] using map_dvd (Int.castRingHom Eis) d
  obtain ⟨V,rfl⟩ := cancel_eis j (B:=B) (by
    rw [h.col,C_scale]
    exact dvd_mul_of_dvd_left dz _)
  exact ⟨U,V,project_by3.mp (by rw [scale_mul];exact h)⟩

theorem AtScale.stable (j : Ramified n) (u : 3∣m) (k : ℕ) :
    AtScale n (27^k*m) P ↔ AtScale n m P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (show AtScale n (27*(27^k*m)) P ↔ AtScale n (27^k*m) P from
      ⟨AtScale.down j (dvd_mul_of_dvd_right u _),AtScale.up⟩).trans ih

#print axioms project_by3
#print axioms AtScale.stable

end ThreeCubesResearch.FixedGrid
