import Dec30QCRayPrepare

/-! Explicit integer identities for the distinguished second point and both polars. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {n c D : ℤ} {M m : ℕ} {A : Vec}

def richPt (k : ℤ) : Vec := ![1+k^3,3*k-1-k^3,3*k*(1-k)]
def richDen (n c : ℤ) (m : ℕ) : ℤ := 3*m*(1-K0 n c m+(K0 n c m)^2)

theorem rich_den_ne (n c : ℤ) (p : 0 < m) : richDen n c m ≠ 0 := by
  have h (k : ℤ) : 0 < 1-k+k^2 := by nlinarith [sq_nonneg (2*k-1)]
  unfold richDen
  exact mul_ne_zero (by positivity) (h _).ne'

theorem rich_level (n c : ℤ) (m : ℕ) :
    cube (richPt (K0 n c m)) = n*(richDen n c m)^3*c := by
  have e (k : ℤ) : cube (richPt k) = 9*k*(1-k+k^2)^3 := by
    simp [cube,richPt];ring
  rw [e,richDen]
  unfold K0
  ring

theorem guard_eq (n c : ℤ) (m : ℕ) (A : Vec) :
    guardVal A n c m = (n*c*(m:ℤ)^2) * richDen n c m * polar (richPt (K0 n c m)) A := by
  have e : rc (A 0) (A 1) (A 2) (K0 n c m) = polar (richPt (K0 n c m)) A := by
    simp [rc,richPt,polar];ring
  rw [guardVal,rg,e,richDen]
  congr 1
  unfold K0
  ring

theorem wall_eq (n c : ℤ) (m : ℕ) (A : Vec) :
    ∃ x y : ℤ, polar A (richPt (K0 n c m))*x + guardVal A n c m*y = wall A := by
  obtain ⟨x,y,z⟩ := res_eval (A 0) (A 1) (A 2) (K0 n c m)
  exact ⟨x,y,by simpa [polar,richPt,guardVal,wall,barrier,re] using z⟩

theorem rich_mark (n c D : ℤ) (m : ℕ) (A : Vec)
    (ns : special n D A ≠ 0) (h : (special n D A).natAbs < m) :
    ((m:ℤ) ∣ richDen n c m) ∧
    ((m:ℤ) ∣ polar A (richPt (K0 n c m)) - mark A) ∧
    (mark A ∣ (m:ℤ) → mark A ∣ polar (richPt (K0 n c m)) A) ∧
    disc (raw A (richPt (K0 n c m)) n D (polar A (richPt (K0 n c m)))
      (polar (richPt (K0 n c m)) A) (richDen n c m) c) ≠ 0 := by
  let B := richPt (K0 n c m)
  have ek : (K0 n c m:ZMod m)=0 := by simp [K0]
  have be : (B 0:ZMod m)=1 := by simp [B,richPt,ek]
  have bf : (B 1:ZMod m)= -1 := by simp [B,richPt,ek]
  have bg : (B 2:ZMod m)=0 := by simp [B,richPt,ek]
  have hu : (richDen n c m:ZMod m)=0 := by simp [richDen]
  obtain ⟨he,hc⟩ := rich_polar A B be bf bg
  have k : mark A ≡ polar A B [ZMOD (m:ℤ)] := by
    rw [←ZMod.intCast_eq_intCast_iff,mark,Int.cast_add,he]
  have l : (A 0)^2-(A 1)^2 ≡ polar B A [ZMOD (m:ℤ)] := by
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_pow,Int.cast_pow,hc]
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hu,k.dvd,fun d => ?_,?_⟩
  · exact (dvd_sub_left (show mark A ∣ A 0^2-A 1^2 from ⟨A 0-A 1,by unfold mark;ring⟩)).mp
      (dvd_trans d l.dvd)
  intro z
  have p := disc_zero A B n D (polar A B) (polar B A) (richDen n c m) c be bf bg he hc hu
  rw [show disc (raw A B n D (polar A B) (polar B A) (richDen n c m) c) = 0 from z,
    Int.modEq_iff_dvd,sub_zero,Int.natCast_dvd] at p
  exact h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ns) p)

#print axioms rich_mark
#print axioms wall_eq

end Kit

end ThreeCubesResearch.QC
