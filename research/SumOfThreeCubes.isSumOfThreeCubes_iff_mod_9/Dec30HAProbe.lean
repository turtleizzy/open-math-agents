import Dec30HAConjugate

/-! Two fixed affine functions recover the residual gradient pairing at every modular quadratic root. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y U V R : Vec} {t : ℤ}

structure Probe (n D : ℤ) (A : Vec) where
  U : Vec
  V : Vec
  a : ℤ
  b : ℤ
  linear : ∀ X t,polar X (point n D A t)-n*denom n D A t^2 ≡
    (dot X U-a)+t*(dot X V-b) [ZMOD t^2-disc D]

theorem probe (n D : ℤ) (A : Vec) : Nonempty (Probe n D A) := by
  choose U V e using fun i : Fin 3 =>
    ((point_int (δ:=disc D) (n:=n) (D:=D) (A:=A) i).pow 2).linear
  obtain ⟨a,b,u⟩ := ((Integral.const n).mul
    ((denom_int (δ:=disc D) (n:=n) (D:=D) (A:=A)).pow 2)).linear
  refine ⟨U,V,a,b,?_⟩
  intro X t
  have v (i : Fin 3) := (e i t).mul_left (X i)
  refine ((((v 0).add (v 1)).add (v 2)).sub (u t)).trans ?_
  unfold dot
  exact Int.modEq_iff_dvd.mpr ⟨0,by ring⟩

def Probe.read (z : Probe n D A) (X : Vec) : ℤ × ℤ := (dot X z.U-z.a,dot X z.V-z.b)

def norm2 (D : ℤ) (w : ℤ × ℤ) := w.1^2+(-disc D)*w.2^2

theorem norm2_pos (h : Good n D A) {w : ℤ × ℤ} (e : w ≠ 0) :
    0 < norm2 D w := by
  have d := neg_pos.mpr (negative h.big)
  unfold norm2
  by_cases z : w.1 = 0
  · have k : w.2 ≠ 0 := fun c => e (Prod.ext z c)
    positivity
  positivity

theorem norm2_dvd {w : ℤ × ℤ} (e : E ∣ w.1+t*w.2) (l : E ∣ t^2-disc D) :
    E ∣ norm2 D w := by
  rw [norm2,show w.1^2+(-disc D)*w.2^2 =
    (w.1+t*w.2)*(w.1-t*w.2)+(t^2-disc D)*w.2^2 by ring]
  exact dvd_add (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_left l _)

theorem Probe.specialize (z : Probe n D A) (X : Vec) (d : E ∣ t^2-disc D) :
    polar X (point n D A t)-n*denom n D A t^2 ≡ (z.read X).1 + t*(z.read X).2 [ZMOD E] :=
  (z.linear X t).of_dvd d

theorem Probe.linear_part (z : Probe n D A) (X : Vec) (d : E ∣ t^2-disc D) :
    polar X (point n D A t) ≡ dot X z.U + t*dot X z.V [ZMOD E] := by
  have k := (z.specialize X d).sub (z.specialize 0 d)
  simp only [Probe.read,polar,dot,Pi.zero_apply,zero_mul] at k ⊢
  exact Int.modEq_iff_dvd.mpr (by
    convert k.dvd using 1
    ring)

#print axioms probe
#print axioms Probe.linear_part

end
end ThreeCubesResearch.HA
