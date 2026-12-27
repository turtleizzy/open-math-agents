import Dec27TriChord
import CubicPath

/-! Norm identities for the usual homogeneous secant on the original surface. -/
namespace ThreeCubesResearch.ThreeFactors.Chord
open NormGrid CubicPath

variable {R : Type*} [CommRing R] {n : R} {P Q : Point R}

def embed (P : Point R) : Row R :=
  ⟨P 1+P 2,P 2+P 0,3*(P 0+P 1),P 0+P 1+P 2,P 3⟩

theorem embed_on (h : CubicPath.On n P) : On n (embed P) := by
  unfold CubicPath.On at h
  simp only [On,embed]
  linear_combination -h

theorem polar (n : R) (P Q : Point R) : L n (embed P) (embed Q)=3*mix n P Q := by
  simp only [L,embed,mix]
  ring

def times3 (X : Row R) : Row R :=
  ⟨3*X.u,3*X.v,3*X.w,3*X.s,3*X.d⟩

theorem compare (n : R) (P Q : Point R) :
    sec n (embed P) (embed Q) = times3 (embed (chord n P Q)) := by
  unfold sec
  rw [polar,polar]
  simp only [lin,embed,times3,chord,Row.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

def HU (P Q : Point R) := H (embed P) (embed Q) (embed P).u (embed Q).u
def HV (P Q : Point R) := H (embed P) (embed Q) (embed P).v (embed Q).v
def HW (P Q : Point R) := H (embed P) (embed Q) (embed P).w (embed Q).w

theorem secant_product (hp : CubicPath.On n P) (hq : CubicPath.On n Q) :
    mul n (mul n (HU P Q) (HV P Q)) (HW P Q) =
      sc 3 (mul n (mul n (W (embed P)) (W (embed Q))) (W (embed (chord n P Q)))) := by
  unfold HU HV HW
  rw [product (embed_on hp) (embed_on hq),compare]
  generalize mul n (W (embed P)) (W (embed Q)) = A
  generalize embed (chord n P Q) = X
  apply Vec.ext <;> simp only [mul,W,times3,sc] <;> ring

theorem secant_norms (hp : CubicPath.On n P) (hq : CubicPath.On n Q) :
    let T := embed (chord n P Q)
    N n (HU P Q)=3*(embed P).u*(embed Q).u*T.u ∧
    N n (HV P Q)=3*(embed P).v*(embed Q).v*T.v ∧
    N n (HW P Q)=3*(embed P).w*(embed Q).w*T.w := by
  simp only [HU,HV,HW,norm_first (embed_on hp) (embed_on hq),
    norm_second (embed_on hp) (embed_on hq),norm_third (embed_on hp) (embed_on hq),
    compare,times3]
  exact ⟨by ring,by ring,by ring⟩

#print axioms secant_norms
#print axioms secant_product
end ThreeCubesResearch.ThreeFactors.Chord
